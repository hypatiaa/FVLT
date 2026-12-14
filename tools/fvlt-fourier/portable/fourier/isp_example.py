"""Four scalar slots in the finite auxiliary operator of ISP paper Lemma 3.2.

At commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b of anthropics/formal-math,
Minimal/Construction.lean L57 sets the seed space to C and its operator to zero.
Minimal/Lemma2Setup.lean L61–68 defines yOp_j(v) = u_j T(v_j) + eta v_{j-1}.
Minimal/Slots.lean L117–120 gives the zero left boundary and successor formula.
With four copies of the seed and the fixture choice eta=1/4, all u_j drop out.
Then y(v) = (0,v0,v1,v2)/4, y^4=0, and the line of the last slot is invariant.
The slot count and eta are example parameters, not inferred tower choices.

Treat the four slot entries as spatial samples v_j. In the workbench convention
alpha_h = sum_j v_j i^(-hj)/4, v_j = sum_k alpha_k i^(kj).
Acting on the k-th synthesis vector gives eta*i^(-k)*i^(kj) at j=1,2,3
and zero at j=0. Its h-th coefficient is eta*i^(-k)*(4*[h=k]-1)/4.
Thus the table below is a change of basis of the slot operator.
"""
from fractions import Fraction

from engine import ToolError


SOURCE = ("https://github.com/anthropics/formal-math/blob/"
          "6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/")


def isp_link(N):
    """Return (source_bin,target_bin) entries as exact Gaussian rational pairs."""
    if type(N) is not int or N != 4:
        raise ToolError("INVALID_ARGUMENT", "The four-slot ISP link requires N = 4")

    # These are the exact fourth roots i^(-k), in source-frequency order.
    phases = ((1, 0), (0, -1), (-1, 0), (0, 1))
    matrix = {}
    for k, (real, imag) in enumerate(phases):
        for h in range(N):
            weight = Fraction(3 if h == k else -1, 16)
            matrix[k, h] = (weight * real, weight * imag)

    context = {
        "title": "ISP link on four scalar slots",
        "description": (
            "The paper’s finite yOp on four copies of its zero-operator seed, "
            "with link weight η = 1/4, sends (v₀,v₁,v₂,v₃) to (0,v₀,v₁,v₂)/4. "
            "The panel takes the normalized four-point DFT of those slot samples."
        ),
        "source_url": SOURCE + "Minimal/Lemma2Setup.lean#L61-L68",
        "theorem_url": SOURCE + "Solution.lean#L18-L19",
        "scope": (
            "This finite auxiliary operator has fourth power zero and preserves the last-slot line. "
            "The linked theorem establishes a bounded operator on complex ℓ² whose only closed invariant subspaces are zero and the whole space. "
            "Four slots and η = 1/4 are choices for this example."
        ),
    }
    return matrix, context
