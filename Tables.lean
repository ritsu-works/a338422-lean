/- Arithmetic verification by blocks, adapted from the A338423 proof by @cdev9
   in lefttosolve2/open-math-agents (Apache-2.0). -/
import Slice0
import Slice1
import Slice2
import Slice3
import Slice4

namespace Square
open OMA.S_oeis_a338423 OMA.Aux338423

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem stepB (f : ℕ → Bool) (m : ℕ)
    (h1 : allB 5 (fun i => f (5 * m + i)) = true)
    (h2 : allB (5 * m) f = true) : allB (5 * m + 5) f = true := by
  simp only [allB, Bool.and_eq_true, Nat.add_zero] at h1 ⊢
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h2⟩

private theorem verified : allB 640 (fun i => checkN (i + 3)) = true :=
  stepB (fun i => checkN (i + 3)) 127 blk127 <|
  stepB (fun i => checkN (i + 3)) 126 blk126 <|
  stepB (fun i => checkN (i + 3)) 125 blk125 <|
  stepB (fun i => checkN (i + 3)) 124 blk124 <|
  stepB (fun i => checkN (i + 3)) 123 blk123 <|
  stepB (fun i => checkN (i + 3)) 122 blk122 <|
  stepB (fun i => checkN (i + 3)) 121 blk121 <|
  stepB (fun i => checkN (i + 3)) 120 blk120 <|
  stepB (fun i => checkN (i + 3)) 119 blk119 <|
  stepB (fun i => checkN (i + 3)) 118 blk118 <|
  stepB (fun i => checkN (i + 3)) 117 blk117 <|
  stepB (fun i => checkN (i + 3)) 116 blk116 <|
  stepB (fun i => checkN (i + 3)) 115 blk115 <|
  stepB (fun i => checkN (i + 3)) 114 blk114 <|
  stepB (fun i => checkN (i + 3)) 113 blk113 <|
  stepB (fun i => checkN (i + 3)) 112 blk112 <|
  stepB (fun i => checkN (i + 3)) 111 blk111 <|
  stepB (fun i => checkN (i + 3)) 110 blk110 <|
  stepB (fun i => checkN (i + 3)) 109 blk109 <|
  stepB (fun i => checkN (i + 3)) 108 blk108 <|
  stepB (fun i => checkN (i + 3)) 107 blk107 <|
  stepB (fun i => checkN (i + 3)) 106 blk106 <|
  stepB (fun i => checkN (i + 3)) 105 blk105 <|
  stepB (fun i => checkN (i + 3)) 104 blk104 <|
  stepB (fun i => checkN (i + 3)) 103 blk103 <|
  stepB (fun i => checkN (i + 3)) 102 blk102 <|
  stepB (fun i => checkN (i + 3)) 101 blk101 <|
  stepB (fun i => checkN (i + 3)) 100 blk100 <|
  stepB (fun i => checkN (i + 3)) 99 blk99 <|
  stepB (fun i => checkN (i + 3)) 98 blk98 <|
  stepB (fun i => checkN (i + 3)) 97 blk97 <|
  stepB (fun i => checkN (i + 3)) 96 blk96 <|
  stepB (fun i => checkN (i + 3)) 95 blk95 <|
  stepB (fun i => checkN (i + 3)) 94 blk94 <|
  stepB (fun i => checkN (i + 3)) 93 blk93 <|
  stepB (fun i => checkN (i + 3)) 92 blk92 <|
  stepB (fun i => checkN (i + 3)) 91 blk91 <|
  stepB (fun i => checkN (i + 3)) 90 blk90 <|
  stepB (fun i => checkN (i + 3)) 89 blk89 <|
  stepB (fun i => checkN (i + 3)) 88 blk88 <|
  stepB (fun i => checkN (i + 3)) 87 blk87 <|
  stepB (fun i => checkN (i + 3)) 86 blk86 <|
  stepB (fun i => checkN (i + 3)) 85 blk85 <|
  stepB (fun i => checkN (i + 3)) 84 blk84 <|
  stepB (fun i => checkN (i + 3)) 83 blk83 <|
  stepB (fun i => checkN (i + 3)) 82 blk82 <|
  stepB (fun i => checkN (i + 3)) 81 blk81 <|
  stepB (fun i => checkN (i + 3)) 80 blk80 <|
  stepB (fun i => checkN (i + 3)) 79 blk79 <|
  stepB (fun i => checkN (i + 3)) 78 blk78 <|
  stepB (fun i => checkN (i + 3)) 77 blk77 <|
  stepB (fun i => checkN (i + 3)) 76 blk76 <|
  stepB (fun i => checkN (i + 3)) 75 blk75 <|
  stepB (fun i => checkN (i + 3)) 74 blk74 <|
  stepB (fun i => checkN (i + 3)) 73 blk73 <|
  stepB (fun i => checkN (i + 3)) 72 blk72 <|
  stepB (fun i => checkN (i + 3)) 71 blk71 <|
  stepB (fun i => checkN (i + 3)) 70 blk70 <|
  stepB (fun i => checkN (i + 3)) 69 blk69 <|
  stepB (fun i => checkN (i + 3)) 68 blk68 <|
  stepB (fun i => checkN (i + 3)) 67 blk67 <|
  stepB (fun i => checkN (i + 3)) 66 blk66 <|
  stepB (fun i => checkN (i + 3)) 65 blk65 <|
  stepB (fun i => checkN (i + 3)) 64 blk64 <|
  stepB (fun i => checkN (i + 3)) 63 blk63 <|
  stepB (fun i => checkN (i + 3)) 62 blk62 <|
  stepB (fun i => checkN (i + 3)) 61 blk61 <|
  stepB (fun i => checkN (i + 3)) 60 blk60 <|
  stepB (fun i => checkN (i + 3)) 59 blk59 <|
  stepB (fun i => checkN (i + 3)) 58 blk58 <|
  stepB (fun i => checkN (i + 3)) 57 blk57 <|
  stepB (fun i => checkN (i + 3)) 56 blk56 <|
  stepB (fun i => checkN (i + 3)) 55 blk55 <|
  stepB (fun i => checkN (i + 3)) 54 blk54 <|
  stepB (fun i => checkN (i + 3)) 53 blk53 <|
  stepB (fun i => checkN (i + 3)) 52 blk52 <|
  stepB (fun i => checkN (i + 3)) 51 blk51 <|
  stepB (fun i => checkN (i + 3)) 50 blk50 <|
  stepB (fun i => checkN (i + 3)) 49 blk49 <|
  stepB (fun i => checkN (i + 3)) 48 blk48 <|
  stepB (fun i => checkN (i + 3)) 47 blk47 <|
  stepB (fun i => checkN (i + 3)) 46 blk46 <|
  stepB (fun i => checkN (i + 3)) 45 blk45 <|
  stepB (fun i => checkN (i + 3)) 44 blk44 <|
  stepB (fun i => checkN (i + 3)) 43 blk43 <|
  stepB (fun i => checkN (i + 3)) 42 blk42 <|
  stepB (fun i => checkN (i + 3)) 41 blk41 <|
  stepB (fun i => checkN (i + 3)) 40 blk40 <|
  stepB (fun i => checkN (i + 3)) 39 blk39 <|
  stepB (fun i => checkN (i + 3)) 38 blk38 <|
  stepB (fun i => checkN (i + 3)) 37 blk37 <|
  stepB (fun i => checkN (i + 3)) 36 blk36 <|
  stepB (fun i => checkN (i + 3)) 35 blk35 <|
  stepB (fun i => checkN (i + 3)) 34 blk34 <|
  stepB (fun i => checkN (i + 3)) 33 blk33 <|
  stepB (fun i => checkN (i + 3)) 32 blk32 <|
  stepB (fun i => checkN (i + 3)) 31 blk31 <|
  stepB (fun i => checkN (i + 3)) 30 blk30 <|
  stepB (fun i => checkN (i + 3)) 29 blk29 <|
  stepB (fun i => checkN (i + 3)) 28 blk28 <|
  stepB (fun i => checkN (i + 3)) 27 blk27 <|
  stepB (fun i => checkN (i + 3)) 26 blk26 <|
  stepB (fun i => checkN (i + 3)) 25 blk25 <|
  stepB (fun i => checkN (i + 3)) 24 blk24 <|
  stepB (fun i => checkN (i + 3)) 23 blk23 <|
  stepB (fun i => checkN (i + 3)) 22 blk22 <|
  stepB (fun i => checkN (i + 3)) 21 blk21 <|
  stepB (fun i => checkN (i + 3)) 20 blk20 <|
  stepB (fun i => checkN (i + 3)) 19 blk19 <|
  stepB (fun i => checkN (i + 3)) 18 blk18 <|
  stepB (fun i => checkN (i + 3)) 17 blk17 <|
  stepB (fun i => checkN (i + 3)) 16 blk16 <|
  stepB (fun i => checkN (i + 3)) 15 blk15 <|
  stepB (fun i => checkN (i + 3)) 14 blk14 <|
  stepB (fun i => checkN (i + 3)) 13 blk13 <|
  stepB (fun i => checkN (i + 3)) 12 blk12 <|
  stepB (fun i => checkN (i + 3)) 11 blk11 <|
  stepB (fun i => checkN (i + 3)) 10 blk10 <|
  stepB (fun i => checkN (i + 3)) 9 blk9 <|
  stepB (fun i => checkN (i + 3)) 8 blk8 <|
  stepB (fun i => checkN (i + 3)) 7 blk7 <|
  stepB (fun i => checkN (i + 3)) 6 blk6 <|
  stepB (fun i => checkN (i + 3)) 5 blk5 <|
  stepB (fun i => checkN (i + 3)) 4 blk4 <|
  stepB (fun i => checkN (i + 3)) 3 blk3 <|
  stepB (fun i => checkN (i + 3)) 2 blk2 <|
  stepB (fun i => checkN (i + 3)) 1 blk1 <|
  stepB (fun i => checkN (i + 3)) 0 blk0 <|
  (rfl : allB (5 * 0) (fun i => checkN (i + 3)) = true)

theorem all_tables (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 642) :
    2 * ((4 + sumB (pos n) n 0 : ℕ) : ℤ) =
    rhs n + 2 * ((sumB (neg n) n 0 : ℕ) : ℤ) := by
  have hc := allB_spec verified (n - 3) (by omega)
  rw [show n - 3 + 3 = n by omega] at hc
  exact of_decide_eq_true hc

end Square
