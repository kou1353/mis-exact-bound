import DegreeFive

namespace PentagonAudit
open DegreeEight
set_option maxRecDepth 64000
set_option maxHeartbeats 80000000

def xCases : List (List Nat) := [[12],[16,24],[18,22],[20,20]]
def sourceRows : List (List Nat) :=
  [[8,10],[10,10],[8,12],[6,14],[10,16,18]] ++
  xCases.map (· ++ [16,16]) ++
  xCases.zipIdx.flatMap fun (x,i) => (xCases.drop i).map (fun y => x++y++[26])
theorem sourceArithmetic : sourceRows.length=19 ∧
    sourceRows.all (fun row =>
      let m := row.foldl max 0
      decide ((row.map (fun d => 10000^d*10821^(m-d))).sum < 10821^m)) = true ∧
    100*10821+2557=1084657 := by decide

theorem adaptedRows :
    let s := DegreeFive.s
    let e := 2*s-DegreeFive.wt 4
    let m := 71324
    [4*e,3*s-DegreeFive.wt 5+2*e,2*(3*s-DegreeFive.wt 5),
      4*s-DegreeFive.wt 6+e,5*s-DegreeFive.wt 7,3*s].all (fun x => decide (m≤x)) = true ∧
    [[10*s,10*s],[10*s,16*s,16*s],[10*s,16*s,18*s],[10*s+e,10*s,26*s],
      [10*s+m,10*s+m,20*s]].all (fun row =>
        row.all (fun d => decide (0<d ∧ d<2^24)) &&
        decide ((row.map DegreeFive.upper).sum≤scale)) = true := by decide

-- Bit i is the i-th vertex alphabetically in the indicated walks.
def diagrams : List (List Nat × List Nat) := [
  ([18,5,10,20,9],[5,9,10,18,20]),
  ([34,5,10,20,40,17],[21,42,9,18,36]),
  ([18,37,10,20,137,66,160,80],[2,32]),
  ([18,37,10,276,73,194,48,32,8],[32,74,384]),
  ([18,37,138,20,73,66,304,4,64],[64,52,384]),
  ([18,37,266,532,73,194,48,3104,4,5128,640,4224,2560],[1024,130,516]),
  ([18,37,266,532,73,194,48,3104,4100,5128,640,4224,2816],[32,2]),
  ([530,5,42,84,9,1156,2312,288,192,1,32,64],[32,196,3584]),
  ([18,37,10,20,73,130,272,288,192],[1,272,130]),
  ([18,2053,10,52,137,72,416,1104,576,1280,640,2],[128,1040,2112]),
  ([2066,4101,10,52,137,72,416,1104,576,1280,2688,1025,2],[128,1042,4160]),
  ([18,37,10,532,73,130,272,288,704,264],[256,130,581]),
  ([2066,5,10,52,137,72,416,1104,576,1280,2688,1025],[64,258,164]),
  ([4,8,73,22,40,80,36],[4,8,83]),
  ([34,5,138,20,40,81,160,68],[32,4]),
  ([34,133,266,84,168,273,8,18,36],[8,64]),
  ([98,133,266,84,168,273,9,18,36],[8,64])]

def opt : List Nat → Nat → Nat
  | [], _ => 0
  | n::ns, allow =>
    if allow=0 then 0 else if allow%2=0 then opt ns (allow/2) else
      max (opt ns (allow/2)) (1+opt ns ((allow/2) ^^^ ((allow/2) &&& n)))

def exchange (rows takes : List Nat) : Bool := Id.run do
  let ids := List.range rows.length
  let full := 2^rows.length-1
  let size := fun (m : Nat) => (ids.filter fun i => m.testBit i).length
  let tails := rows.zipIdx.map (fun (r,i) => r >>> (i+1))
  let ports := ids.filter fun i => size rows[i]! < 3
  let options := takes.map fun t =>
    let use := ids.filter (fun i => t.testBit i)
    let adjacent := use.foldl (fun r i => r ||| rows[i]!) 0
    (t,use,full ^^^ (t ||| adjacent),adjacent)
  return options.all (fun (t,_,_,adjacent) => (t &&& adjacent)==0) &&
    (List.range (2^ports.length)).all fun m =>
      let blocked := ports.zipIdx.foldl (fun b (i,j) => if m.testBit j then b+2^i else b) 0
      let avail := full ^^^ blocked
      let best := opt tails avail
      options.any fun (_,use,rest,_) =>
        let paid := (use.filter fun i => blocked.testBit i).map (fun i => 3-size rows[i]!)
        decide (best+paid.sum ≤ use.length+opt tails (rest &&& avail))

theorem diagramExchanges : diagrams.all (fun (g,t) => exchange g t) = true := by decide

-- The digits choose c, d, e, or a fresh vertex independently for each
-- of the four unknown vertices of a hexagon sharing ab with abcdea.
def intersectingCycles (code : Nat) : Bool := Id.run do
  let inner := (List.range 4).map fun j =>
    let digit := code / 4^j % 4
    if digit==3 then 5+j else 2+digit
  if inner.eraseDups.length != 4 then return false
  let pent : List Nat := [0,1,2,3,4,0]
  let hex := [0,1] ++ inner ++ [0]
  let edges := pent.zip pent.tail ++ hex.zip hex.tail
  let rows := (List.range 9).map fun u =>
    (edges.filterMap fun (a,b) => if a==u then some b else if b==u then some a else none).eraseDups
  return rows.all (fun r => r.length≤3) && (List.range 9).all (fun u =>
    (List.range u).all fun v =>
      let common := rows[u]!.filter (fun x => rows[v]!.contains x)
      common.length ≤ (if rows[u]!.contains v then 0 else 1))

theorem allIntersectingOrientations :
    (List.range 256).filter intersectingCycles = [159,188,191,244,252,255] := by decide

theorem evenDropRoundsUp (n r k : Nat) (raw : 2*k+1 ≤ 2*n-2*r) :
    2*k+2 ≤ 2*n-2*r := by omega

#print axioms sourceArithmetic
#print axioms adaptedRows
#print axioms diagramExchanges
#print axioms allIntersectingOrientations
#print axioms evenDropRoundsUp
end PentagonAudit
