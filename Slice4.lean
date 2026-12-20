/- Arithmetic verification by blocks, adapted from the A338423 proof by @cdev9
   in lefttosolve2/open-math-agents (Apache-2.0). -/
import Numbers

namespace Square
open OMA.S_oeis_a338423 OMA.Aux338423

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem blk4 : allB 5 (fun i => checkN (5 * 4 + i + 3)) = true := by decide +kernel
theorem blk9 : allB 5 (fun i => checkN (5 * 9 + i + 3)) = true := by decide +kernel
theorem blk14 : allB 5 (fun i => checkN (5 * 14 + i + 3)) = true := by decide +kernel
theorem blk19 : allB 5 (fun i => checkN (5 * 19 + i + 3)) = true := by decide +kernel
theorem blk24 : allB 5 (fun i => checkN (5 * 24 + i + 3)) = true := by decide +kernel
theorem blk29 : allB 5 (fun i => checkN (5 * 29 + i + 3)) = true := by decide +kernel
theorem blk34 : allB 5 (fun i => checkN (5 * 34 + i + 3)) = true := by decide +kernel
theorem blk39 : allB 5 (fun i => checkN (5 * 39 + i + 3)) = true := by decide +kernel
theorem blk44 : allB 5 (fun i => checkN (5 * 44 + i + 3)) = true := by decide +kernel
theorem blk49 : allB 5 (fun i => checkN (5 * 49 + i + 3)) = true := by decide +kernel
theorem blk54 : allB 5 (fun i => checkN (5 * 54 + i + 3)) = true := by decide +kernel
theorem blk59 : allB 5 (fun i => checkN (5 * 59 + i + 3)) = true := by decide +kernel
theorem blk64 : allB 5 (fun i => checkN (5 * 64 + i + 3)) = true := by decide +kernel
theorem blk69 : allB 5 (fun i => checkN (5 * 69 + i + 3)) = true := by decide +kernel
theorem blk74 : allB 5 (fun i => checkN (5 * 74 + i + 3)) = true := by decide +kernel
theorem blk79 : allB 5 (fun i => checkN (5 * 79 + i + 3)) = true := by decide +kernel
theorem blk84 : allB 5 (fun i => checkN (5 * 84 + i + 3)) = true := by decide +kernel
theorem blk89 : allB 5 (fun i => checkN (5 * 89 + i + 3)) = true := by decide +kernel
theorem blk94 : allB 5 (fun i => checkN (5 * 94 + i + 3)) = true := by decide +kernel
theorem blk99 : allB 5 (fun i => checkN (5 * 99 + i + 3)) = true := by decide +kernel
theorem blk104 : allB 5 (fun i => checkN (5 * 104 + i + 3)) = true := by decide +kernel
theorem blk109 : allB 5 (fun i => checkN (5 * 109 + i + 3)) = true := by decide +kernel
theorem blk114 : allB 5 (fun i => checkN (5 * 114 + i + 3)) = true := by decide +kernel
theorem blk119 : allB 5 (fun i => checkN (5 * 119 + i + 3)) = true := by decide +kernel
theorem blk124 : allB 5 (fun i => checkN (5 * 124 + i + 3)) = true := by decide +kernel
end Square
