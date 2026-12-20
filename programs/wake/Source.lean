import Exec
open Embedded
namespace Wake

def reply (r pad op : Nat) := if op = 901 then r else if op = 903 then pad else 0

-- ExternalWakeUp.ino blob aed57c49047b45ae8d7dbdb55c1653c252272477, setup IR SHA256 88e92179d07ea5563c1456033171317e597b9b33fd2bd5747a6872178dded863
def llvmExternalWakeUp (initial r pad : Nat) : Option (Nat × Array Row) :=
  let v1 : Nat := reply r pad 1
  let v2 : Nat := reply r pad 2
  let v3 : Nat := initial
  let v4 : Nat := v3 + 1
  let v5 : Nat := reply r pad 900
  let v6 : Nat := reply r pad 901
  let v7 : Nat := (v6 + 4294967294) % 4294967296
  let v8 : Prop := v7 < 5
  let v9 : Nat := if v8 then 902 else 905
  let v10 : Nat := reply r pad v9
  let v11 : Nat := reply r pad 909
  let v12 : Nat := reply r pad 910
  let v13 : Nat := reply r pad 911
  let v14 : Nat := reply r pad 902
  if v3 < 2147483647 then
    some (v4, #[#[1,115200,0,v1],
      #[2,1000,0,v2],
      #[900,v4,0,v5],
      #[901,0,0,v6],
      #[v9,v6,0,v10],
      #[909,33,1,v11],
      #[910,33,0,v12],
      #[911,33,0,v13],
      #[902,7,0,v14],
      #[912,0,0,0]])
  else none

-- TimerWakeUp.ino blob a6e88557b46ff5b2b2544d72fb994b2e939c75fa, setup IR SHA256 d660d440e0191de0220ecc5b327c60f5e1bcb59615bd5842acbb0cdb0c6c4383
def llvmTimerWakeUp (initial r pad : Nat) : Option (Nat × Array Row) :=
  let v1 : Nat := reply r pad 1
  let v2 : Nat := reply r pad 2
  let v3 : Nat := initial
  let v4 : Nat := v3 + 1
  let v5 : Nat := reply r pad 900
  let v6 : Nat := reply r pad 901
  let v7 : Nat := (v6 + 4294967294) % 4294967296
  let v8 : Prop := v7 < 5
  let v9 : Nat := if v8 then 902 else 905
  let v10 : Nat := reply r pad v9
  let v11 : Nat := reply r pad 907
  let v12 : Nat := reply r pad 908
  let v13 : Nat := reply r pad 902
  let v14 : Nat := reply r pad 915
  if v3 < 2147483647 then
    some (v4, #[#[1,115200,0,v1],
      #[2,1000,0,v2],
      #[900,v4,0,v5],
      #[901,0,0,v6],
      #[v9,v6,0,v10],
      #[907,5000000,0,v11],
      #[908,5,0,v12],
      #[902,7,0,v13],
      #[915,0,0,v14],
      #[912,0,0,0]])
  else none

-- TouchWakeUp.ino blob 9d2b248ba44def2fe7b45af99f4ac1bc5c34c45c, setup IR SHA256 920410236005088118f643e7270c812387a073619167059bc5f8dae577f25617
def llvmTouchWakeUp (initial r pad : Nat) : Option (Nat × Array Row) :=
  let v1 : Nat := reply r pad 1
  let v2 : Nat := reply r pad 2
  let v3 : Nat := initial
  let v4 : Nat := v3 + 1
  let v5 : Nat := reply r pad 900
  let v6 : Nat := reply r pad 901
  let v7 : Nat := (v6 + 4294967294) % 4294967296
  let v8 : Prop := v7 < 5
  let v9 : Nat := if v8 then 902 else 905
  let v10 : Nat := reply r pad v9
  let v11 : Nat := reply r pad 903
  let _touchPin := v11
  let v12 : Prop := v11 < 15
  let v13 : Nat := if v12 then v11 else 8
  let v14 : Nat := if v12 then 904 else 902
  let v15 : Nat := reply r pad v14
  let v16 : Nat := reply r pad 906
  let v17 : Nat := reply r pad 902
  if v3 < 2147483647 then
    some (v4, #[#[1,115200,0,v1],
      #[2,1000,0,v2],
      #[900,v4,0,v5],
      #[901,0,0,v6],
      #[v9,v6,0,v10],
      #[903,0,0,v11],
      #[v14,v13,0,v15],
      #[906,3,500,v16],
      #[902,7,0,v17],
      #[912,0,0,0]])
  else none

end Wake
