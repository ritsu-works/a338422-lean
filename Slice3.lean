/- Arithmetic verification by blocks, adapted from the A338423 proof by @cdev9
   in lefttosolve2/open-math-agents (Apache-2.0). -/
import Numbers

namespace Square
open OMA.S_oeis_a338423 OMA.Aux338423

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem blk3 : allB 5 (fun i => checkN (5 * 3 + i + 3)) = true := by decide +kernel
theorem blk8 : allB 5 (fun i => checkN (5 * 8 + i + 3)) = true := by decide +kernel
theorem blk13 : allB 5 (fun i => checkN (5 * 13 + i + 3)) = true := by decide +kernel
theorem blk18 : allB 5 (fun i => checkN (5 * 18 + i + 3)) = true := by decide +kernel
theorem blk23 : allB 5 (fun i => checkN (5 * 23 + i + 3)) = true := by decide +kernel
theorem blk28 : allB 5 (fun i => checkN (5 * 28 + i + 3)) = true := by decide +kernel
theorem blk33 : allB 5 (fun i => checkN (5 * 33 + i + 3)) = true := by decide +kernel
theorem blk38 : allB 5 (fun i => checkN (5 * 38 + i + 3)) = true := by decide +kernel
theorem blk43 : allB 5 (fun i => checkN (5 * 43 + i + 3)) = true := by decide +kernel
theorem blk48 : allB 5 (fun i => checkN (5 * 48 + i + 3)) = true := by decide +kernel
theorem blk53 : allB 5 (fun i => checkN (5 * 53 + i + 3)) = true := by decide +kernel
theorem blk58 : allB 5 (fun i => checkN (5 * 58 + i + 3)) = true := by decide +kernel
theorem blk63 : allB 5 (fun i => checkN (5 * 63 + i + 3)) = true := by decide +kernel
theorem blk68 : allB 5 (fun i => checkN (5 * 68 + i + 3)) = true := by decide +kernel
theorem blk73 : allB 5 (fun i => checkN (5 * 73 + i + 3)) = true := by decide +kernel
theorem blk78 : allB 5 (fun i => checkN (5 * 78 + i + 3)) = true := by decide +kernel
theorem blk83 : allB 5 (fun i => checkN (5 * 83 + i + 3)) = true := by decide +kernel
theorem blk88 : allB 5 (fun i => checkN (5 * 88 + i + 3)) = true := by decide +kernel
theorem blk93 : allB 5 (fun i => checkN (5 * 93 + i + 3)) = true := by decide +kernel
theorem blk98 : allB 5 (fun i => checkN (5 * 98 + i + 3)) = true := by decide +kernel
theorem blk103 : allB 5 (fun i => checkN (5 * 103 + i + 3)) = true := by decide +kernel
theorem blk108 : allB 5 (fun i => checkN (5 * 108 + i + 3)) = true := by decide +kernel
theorem blk113 : allB 5 (fun i => checkN (5 * 113 + i + 3)) = true := by decide +kernel
theorem blk118 : allB 5 (fun i => checkN (5 * 118 + i + 3)) = true := by decide +kernel
theorem blk123 : allB 5 (fun i => checkN (5 * 123 + i + 3)) = true := by decide +kernel
end Square
