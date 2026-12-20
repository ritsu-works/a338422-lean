/- Arithmetic verification by blocks, adapted from the A338423 proof by @cdev9
   in lefttosolve2/open-math-agents (Apache-2.0). -/
import Numbers

namespace Square
open OMA.S_oeis_a338423 OMA.Aux338423

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem blk1 : allB 5 (fun i => checkN (5 * 1 + i + 3)) = true := by decide +kernel
theorem blk6 : allB 5 (fun i => checkN (5 * 6 + i + 3)) = true := by decide +kernel
theorem blk11 : allB 5 (fun i => checkN (5 * 11 + i + 3)) = true := by decide +kernel
theorem blk16 : allB 5 (fun i => checkN (5 * 16 + i + 3)) = true := by decide +kernel
theorem blk21 : allB 5 (fun i => checkN (5 * 21 + i + 3)) = true := by decide +kernel
theorem blk26 : allB 5 (fun i => checkN (5 * 26 + i + 3)) = true := by decide +kernel
theorem blk31 : allB 5 (fun i => checkN (5 * 31 + i + 3)) = true := by decide +kernel
theorem blk36 : allB 5 (fun i => checkN (5 * 36 + i + 3)) = true := by decide +kernel
theorem blk41 : allB 5 (fun i => checkN (5 * 41 + i + 3)) = true := by decide +kernel
theorem blk46 : allB 5 (fun i => checkN (5 * 46 + i + 3)) = true := by decide +kernel
theorem blk51 : allB 5 (fun i => checkN (5 * 51 + i + 3)) = true := by decide +kernel
theorem blk56 : allB 5 (fun i => checkN (5 * 56 + i + 3)) = true := by decide +kernel
theorem blk61 : allB 5 (fun i => checkN (5 * 61 + i + 3)) = true := by decide +kernel
theorem blk66 : allB 5 (fun i => checkN (5 * 66 + i + 3)) = true := by decide +kernel
theorem blk71 : allB 5 (fun i => checkN (5 * 71 + i + 3)) = true := by decide +kernel
theorem blk76 : allB 5 (fun i => checkN (5 * 76 + i + 3)) = true := by decide +kernel
theorem blk81 : allB 5 (fun i => checkN (5 * 81 + i + 3)) = true := by decide +kernel
theorem blk86 : allB 5 (fun i => checkN (5 * 86 + i + 3)) = true := by decide +kernel
theorem blk91 : allB 5 (fun i => checkN (5 * 91 + i + 3)) = true := by decide +kernel
theorem blk96 : allB 5 (fun i => checkN (5 * 96 + i + 3)) = true := by decide +kernel
theorem blk101 : allB 5 (fun i => checkN (5 * 101 + i + 3)) = true := by decide +kernel
theorem blk106 : allB 5 (fun i => checkN (5 * 106 + i + 3)) = true := by decide +kernel
theorem blk111 : allB 5 (fun i => checkN (5 * 111 + i + 3)) = true := by decide +kernel
theorem blk116 : allB 5 (fun i => checkN (5 * 116 + i + 3)) = true := by decide +kernel
theorem blk121 : allB 5 (fun i => checkN (5 * 121 + i + 3)) = true := by decide +kernel
theorem blk126 : allB 5 (fun i => checkN (5 * 126 + i + 3)) = true := by decide +kernel
end Square
