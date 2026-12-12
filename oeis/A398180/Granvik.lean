import Std

/-! The row identities in OEIS A398180, using zero-based row and column numbers.
    All sums and recurrences below are over the integers. -/
namespace Granvik

def sum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sum f n + f n

def T (n : Nat) : Nat → Int
  | 0 => 1
  | k+1 => n * sum (fun i => T i k) n

def fac : Nat → Int
  | 0 => 1
  | n+1 => (n+1 : Nat) * fac n

theorem sum_zero (f : Nat → Int) (n : Nat)
    (h : ∀ i < n, f i = 0) : sum f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, ih (by intros i hi; exact h i (by omega)), h n (by omega), Int.add_zero]

theorem outside (n k : Nat) (h : n < k) : T n k = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [T, sum_zero _ n (by intro i hi; exact ih i (by omega)), Int.mul_zero]

theorem diagonal (n : Nat) : T n n = fac n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [T, sum, sum_zero _ n (by intro i hi; exact outside i n hi),
      Int.zero_add, ih, fac]

theorem second (n : Nat) : T n 1 = (n : Int) * n := by
  have h : sum (fun i => T i 0) n = (n : Int) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sum, ih, T, Int.natCast_succ]
  rw [T, h]

/-- Sequence A125062, including its initial 1 before the subdiagonal.
    For n ≥ 1 this is n! times (1 + H_{n-1}). -/
def hills : Nat → Int
  | 0 => 1
  | 1 => 1
  | n+2 => (n+2 : Nat) * (hills (n+1) + fac n)

theorem subdiagonal (n : Nat) : T (n+1) n = hills (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [T, sum, sum, sum_zero _ n (by intro i hi; exact outside i n hi),
        Int.zero_add, diagonal, ih, hills, Int.add_comm (fac n)]

/-- Unsigned Stirling numbers of the first kind. -/
def stirling : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | n+1, k+1 => stirling n k + n * stirling n (k+1)

theorem oneCycle (n : Nat) : stirling (n+1) 1 = fac n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stirling, stirling, ih, Int.zero_add, fac]

/-- Meya's A125062 formula at index n+1. -/
theorem firstBelow (n : Nat) :
    T (n+1) n = (n : Int) * fac n + stirling (n+2) 2 := by
  rw [subdiagonal]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hills, stirling, oneCycle, ih, fac]
    simp only [Int.natCast_succ]
    grind

def row (x : Int) (n : Nat) := sum (fun k => T n k * x^k) (n+1)

theorem extend (x : Int) (i n : Nat) (h : i < n) :
    sum (fun k => T i k * x^k) n = row x i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h' : i = n
    · subst n; rfl
    · rw [sum, outside i n (by omega), Int.zero_mul, Int.add_zero, ih (by omega)]

theorem exchange (f : Nat → Nat → Int) (n m : Nat) :
    sum (fun i => sum (f i) m) n = sum (fun j => sum (fun i => f i j) n) m := by
  have add (a b : Nat → Int) (k : Nat) :
      sum (fun j => a j + b j) k = sum a k + sum b k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [sum, ih]; omega
  induction n with
  | zero =>
    rw [sum, sum_zero _ m (by intros; rfl)]
  | succ n ih =>
    simp only [sum, ih]
    exact (add (fun j => sum (fun i => f i j) n) (f n) m).symm

theorem row_formula (x : Int) (n : Nat) :
    row x n = 1 + (n : Int) * x * sum (row x) n := by
  have shift (f : Nat → Int) (k : Nat) :
      sum f (k+1) = f 0 + sum (fun i => f (i+1)) k := by
    induction k with
    | zero => simp [sum]
    | succ k ih => simp only [sum, ← Int.add_assoc] at *; omega
  have scale (c : Int) (a : Nat → Int) (k : Nat) :
      sum (fun i => c * a i) k = c * sum a k := by
    induction k with
    | zero => simp [sum]
    | succ k ih => simp only [sum, ih, Int.mul_add]
  have congrSum (a b : Nat → Int) (k : Nat) (h : ∀ i < k, a i = b i) :
      sum a k = sum b k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [sum, h k (by omega), ih (by intros i hi; exact h i (by omega))]
  unfold row
  rw [shift, T, Int.pow_zero, Int.mul_one]
  congr 1
  let f := fun (i k : Nat) => T i k * x^k
  calc
    _ = sum (fun k => (n : Int) * x * sum (fun i => f i k) n) n := by
      apply congrSum
      intro k _
      have aux : sum (fun i => f i k) n = x^k * sum (fun i => T i k) n := by
        rw [← scale]
        exact congrSum _ _ n (fun i _ => Int.mul_comm _ _)
      rw [T, Int.pow_succ, aux]
      grind
    _ = _ := by
      rw [scale, ← exchange f]
      congr 1
      exact congrSum _ _ n (fun i hi => extend x i n hi)

/-- The order-two recurrence of A193657. -/
def ordinary : Nat → Int
  | 0 => 1
  | 1 => 2
  | n+2 => ((n : Int)+4) * ordinary (n+1) - ((n : Int)+1) * ordinary n

/-- The defining recurrence of A000255. -/
def alternating : Nat → Int
  | 0 => 1
  | 1 => 1
  | n+2 => ((n : Int)+2) * alternating (n+1) + ((n : Int)+1) * alternating n

theorem ordinary_step (n : Nat) :
    row 1 (n+2) = ((n : Int)+4) * row 1 (n+1) - ((n : Int)+1) * row 1 n := by
  have a := row_formula 1 n
  have b := row_formula 1 (n+1)
  have c := row_formula 1 (n+2)
  simp only [sum, Int.natCast_succ] at b c
  grind

theorem rows (n : Nat) : row 1 n = ordinary n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 => rw [ordinary_step, rows (n+1), rows n, ordinary]

theorem alternating_step (n : Nat) :
    row (-1) (n+4) = -((n : Int)+2) * row (-1) (n+3) + ((n : Int)+1) * row (-1) (n+2) := by
  have a := row_formula (-1) (n+2)
  have b := row_formula (-1) (n+3)
  have c := row_formula (-1) (n+4)
  simp only [sum, Int.natCast_succ] at a b c
  grind

theorem signedRows (n : Nat) : (-1 : Int)^(n+1) * row (-1) (n+2) = alternating n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    rw [alternating, ← signedRows (n+1), ← signedRows n, alternating_step]
    simp only [Int.pow_succ]
    grind

theorem alternatingSum (n : Nat) :
    sum (fun k => T (n+2) k * (-1 : Int)^(n+(k+1))) (n+3) = alternating n := by
  rw [← signedRows n]
  unfold row
  generalize n+3 = m
  induction m with
  | zero => simp [sum]
  | succ m ih =>
    simp only [sum, Int.mul_add, Int.pow_add, Int.pow_succ]
    grind

#print axioms diagonal
#print axioms second
#print axioms firstBelow
#print axioms rows
#print axioms alternatingSum
end Granvik
