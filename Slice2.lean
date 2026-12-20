/- Arithmetic verification by blocks, adapted from the A338423 proof by @cdev9
   in lefttosolve2/open-math-agents (Apache-2.0). -/
import Numbers

namespace Square
open OMA.S_oeis_a338423 OMA.Aux338423

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem blk2 : allB 5 (fun i => checkN (5 * 2 + i + 3)) = true := by decide +kernel
theorem blk7 : allB 5 (fun i => checkN (5 * 7 + i + 3)) = true := by decide +kernel
theorem blk12 : allB 5 (fun i => checkN (5 * 12 + i + 3)) = true := by decide +kernel
theorem blk17 : allB 5 (fun i => checkN (5 * 17 + i + 3)) = true := by decide +kernel
theorem blk22 : allB 5 (fun i => checkN (5 * 22 + i + 3)) = true := by decide +kernel
theorem blk27 : allB 5 (fun i => checkN (5 * 27 + i + 3)) = true := by decide +kernel
theorem blk32 : allB 5 (fun i => checkN (5 * 32 + i + 3)) = true := by decide +kernel
theorem blk37 : allB 5 (fun i => checkN (5 * 37 + i + 3)) = true := by decide +kernel
theorem blk42 : allB 5 (fun i => checkN (5 * 42 + i + 3)) = true := by decide +kernel
theorem blk47 : allB 5 (fun i => checkN (5 * 47 + i + 3)) = true := by decide +kernel
theorem blk52 : allB 5 (fun i => checkN (5 * 52 + i + 3)) = true := by decide +kernel
theorem blk57 : allB 5 (fun i => checkN (5 * 57 + i + 3)) = true := by decide +kernel
theorem blk62 : allB 5 (fun i => checkN (5 * 62 + i + 3)) = true := by decide +kernel
theorem blk67 : allB 5 (fun i => checkN (5 * 67 + i + 3)) = true := by decide +kernel
theorem blk72 : allB 5 (fun i => checkN (5 * 72 + i + 3)) = true := by decide +kernel
theorem blk77 : allB 5 (fun i => checkN (5 * 77 + i + 3)) = true := by decide +kernel
theorem blk82 : allB 5 (fun i => checkN (5 * 82 + i + 3)) = true := by decide +kernel
theorem blk87 : allB 5 (fun i => checkN (5 * 87 + i + 3)) = true := by decide +kernel
theorem blk92 : allB 5 (fun i => checkN (5 * 92 + i + 3)) = true := by decide +kernel
theorem blk97 : allB 5 (fun i => checkN (5 * 97 + i + 3)) = true := by decide +kernel
theorem blk102 : allB 5 (fun i => checkN (5 * 102 + i + 3)) = true := by decide +kernel
theorem blk107 : allB 5 (fun i => checkN (5 * 107 + i + 3)) = true := by decide +kernel
theorem blk112 : allB 5 (fun i => checkN (5 * 112 + i + 3)) = true := by decide +kernel
theorem blk117 : allB 5 (fun i => checkN (5 * 117 + i + 3)) = true := by decide +kernel
theorem blk122 : allB 5 (fun i => checkN (5 * 122 + i + 3)) = true := by decide +kernel
theorem blk127 : allB 5 (fun i => checkN (5 * 127 + i + 3)) = true := by decide +kernel
end Square
