import Std

/-! A counterexample to Conjecture B in https://math.stackexchange.com/q/5158273.
    A move is ordered, with the highlighted cell second. -/
namespace Domino

abbrev Cell := Int × Int
abbrev Move := Cell × Cell

def neighbors (a : Cell) : List Cell :=
  [(a.1+1,a.2),(a.1-1,a.2),(a.1,a.2+1),(a.1,a.2-1)]

def horizontal (m : Move) : Bool := m.1.1 == m.2.1

def add (s : List Cell) (m : Move) := m.1 :: m.2 :: s

def corners (x : Cell) : List Cell :=
  [x,(x.1-1,x.2),(x.1,x.2-1),(x.1-1,x.2-1)]

def full (s : List Cell) (p : Cell) : Bool :=
  s.contains p && s.contains (p.1+1,p.2) &&
  s.contains (p.1,p.2+1) && s.contains (p.1+1,p.2+1)

/-- For a fresh domino, every newly filled block contains one of the
    two new cells. Repeated positions have no effect on any test. -/
def completed (s : List Cell) (m : Move) : List Cell :=
  (corners m.1 ++ corners m.2).filter (full (add s m))

def fresh (s : List Cell) (m : Move) : Bool :=
  !(s.contains m.1) && !(s.contains m.2) && (neighbors m.1).contains m.2

def alignedOK (prev now : List Cell) : Bool :=
  prev.isEmpty || now.all fun p => prev.any fun q => p.1 != q.1 && p.2 != q.2

/-- All two-step placements from the previous highlight, on the full lattice. -/
def candidates (h : Cell) : List Move :=
  (neighbors h).flatMap fun x => (neighbors x).map fun y => (x,y)

/-- A completing placement automatically satisfies perpendicularity rule P. -/
def canComplete (s prev : List Cell) (h : Cell) : Bool :=
  (candidates h).any fun m =>
    fresh s m &&
    let c := completed s m
    !c.isEmpty && alignedOK prev c

def play (s prev : List Cell) (last : Move) : List Move → Bool
  | [] => true
  | m :: ms =>
    let c := completed s m
    fresh s m && (neighbors last.2).contains m.1 &&
    alignedOK prev c &&
    (!c.isEmpty || (horizontal m != horizontal last && !canComplete s prev last.2)) &&
    play (add s m) (if c.isEmpty then prev else c) m ms

def legal : List Move → Bool
  | [] => true
  | m :: ms => fresh [] m && play (add [] m) [] m ms

def containsFive (moves : List Move) (p : Cell) : Bool :=
  let s := moves.flatMap fun m => [m.1,m.2]
  (List.range 5).all fun i => (List.range 5).all fun j =>
    s.contains (p.1 + (i : Int), p.2 + (j : Int))

def witness : List Move := [
  ((2, 5), (2, 6)),
  ((1, 6), (1, 5)),
  ((1, 4), (0, 4)),
  ((0, 5), (-1, 5)),
  ((-2, 5), (-2, 6)),
  ((-3, 6), (-3, 5)),
  ((-3, 4), (-4, 4)),
  ((-4, 3), (-3, 3)),
  ((-2, 3), (-2, 2)),
  ((-3, 2), (-3, 1)),
  ((-3, 0), (-2, 0)),
  ((-1, 0), (-1, -1)),
  ((0, -1), (0, 0)),
  ((0, 1), (1, 1)),
  ((1, 0), (2, 0)),
  ((3, 0), (3, -1)),
  ((4, -1), (4, 0)),
  ((4, 1), (5, 1)),
  ((5, 2), (4, 2)),
  ((4, 3), (4, 4)),
  ((3, 4), (2, 4)),
  ((2, 3), (3, 3)),
  ((3, 2), (3, 1)),
  ((2, 1), (2, 2)),
  ((1, 2), (0, 2)),
  ((0, 3), (1, 3))
  ]

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem certificate :
    witness.length = 26 ∧ legal witness = true ∧ containsFive witness (0,0) = true := by
  decide +kernel

theorem conjectureB_false :
    ¬ (∀ (ms : List Move) (p : Cell), legal ms = true → containsFive ms p = false) := by
  intro h
  have eq := h witness (0,0) certificate.2.1
  rw [certificate.2.2] at eq
  contradiction

#print axioms conjectureB_false
end Domino
