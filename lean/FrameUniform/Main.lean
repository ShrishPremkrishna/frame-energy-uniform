import FrameUniform.Aligned
import FrameUniform.Blocks
import FrameUniform.Eligibility
import FrameUniform.Extraction
import FrameUniform.Polynomial
import FrameUniform.Repeated
import FrameUniform.Rowbounds
import FrameUniform.Separation

/-!
# The theorem
-/

namespace FrameUniform

/-- The exact transition for every multiplicity `k` with `log k ≥ 10 ^ 100`, over the real or the complex numbers. -/
theorem transitionTheorem {𝕜 : Type} [RCLike 𝕜] : TransitionTheorem 𝕜 :=
  transition_of_parts part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12

end FrameUniform
