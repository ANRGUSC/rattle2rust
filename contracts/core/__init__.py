"""Portable, sorted scalar predicates. Slot zero is the result. Arguments start at one."""

from dataclasses import dataclass
from enum import Enum


class Sort(str, Enum):
    NAT = "nat"
    BOOL = "bool"
    PROP = "prop"


N, B, P = Sort.NAT, Sort.BOOL, Sort.PROP
# This signature fixes constructor order and operand sorts independently of the frontend.
OPS = {
    "nLit": (N,),
    "nRef": (N,),
    "bRef": (B,),
    "bYes": (B,),
    "bNo": (B,),
    "nPlus": (N, N, N),
    "nMinus": (N, N, N),
    "nTimes": (N, N, N),
    "nDiv": (N, N, N),
    "nRem": (N, N, N),
    "nPick": (N, B, N, N),
    "bSame": (B, N, N),
    "bNeg": (B, B),
    "bPick": (B, B, B, B),
    "pTop": (P,),
    "pEqN": (P, N, N),
    "pEqB": (P, B, B),
    "pLt": (P, N, N),
    "pLe": (P, N, N),
    "pBoth": (P, P, P),
    "pIff": (P, P, P),
}


@dataclass(frozen=True)
class Term:
    op: str
    args: tuple = ()
    value: int | None = None

    def __post_init__(self):
        if (
            self.op not in OPS
            or type(self.args) != tuple
            or any(not isinstance(a, Term) for a in self.args)
        ):
            raise ValueError("unknown or malformed term")
        if tuple(a.sort for a in self.args) != OPS[self.op][1:]:
            raise ValueError("ill-sorted " + self.op)
        if self.op in ("nLit", "nRef", "bRef"):
            if type(self.value) != int or self.value < 0:
                raise ValueError("unsigned literal or index required")
        elif self.value is not None:
            raise ValueError("spurious payload")
        if self.op == "nPick" and self.args[0].op != "bRef":
            raise ValueError("numerical condition must be a flag slot")

    @property
    def sort(self):
        return OPS[self.op][0]

    def walk(self):
        yield self
        for child in self.args:
            yield from child.walk()

    def text(self):
        """One constructor spelling parsed verbatim by both proof assistants."""
        if self.value is not None:
            return f"({self.op} {self.value})"
        if not self.args:
            return self.op
        parts = [a.text() for a in self.args]
        if self.op == "nPick":
            parts[0] = str(self.args[0].value)
        return "(" + " ".join([self.op, *parts]) + ")"


def node(op, *args):
    return Term(op, args)


def ref(index, sort):
    if sort not in (N, B):
        raise ValueError("only scalars can be bound")
    return Term("nRef" if sort == N else "bRef", value=index)


def literal(k):
    return Term("nLit", value=k)


@dataclass(frozen=True)
class Contract:
    inputs: tuple[Sort, ...]
    result: Sort
    pre: Term
    post: Term
    mode: str

    def __post_init__(self):
        if self.mode not in ("partial", "noPanic", "total"):
            raise ValueError("unsupported effect mode")
        slots = (self.result,) + self.inputs
        if not all(isinstance(s, Sort) and s in (N, B) for s in slots):
            raise ValueError("scalar signature required")
        for is_pre, e in [(True, self.pre), (False, self.post)]:
            if e.sort != P:
                raise ValueError("expected a proposition")
            for t in e.walk():
                if t.op in ("nRef", "bRef"):
                    i = t.value
                    if (is_pre and not i) or i >= len(slots) or slots[i] != t.sort:
                        raise ValueError("invalid slot")

    def record(self):
        return dict(
            inputs=[s.value for s in self.inputs],
            result=self.result.value,
            pre=self.pre.text(),
            post=self.post.text(),
            mode=self.mode,
        )
