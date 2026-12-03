import AlonKimAnalysis.RealSmallRounding
import AlonKimAnalysis.BoundedAssembly
import AlonKimAnalysis.KahnVerified
import AlonKimAnalysis.KahnStatement

/-! The sampler, auxiliary hypergraphs, and colouring transfer in the
statement of Theorem 1.1. -/

namespace AlonKim.Analysis

open AlonKimAnalysis.BoundedProfitInterface (UniformBoundedProfitFor)

/-- A verified bounded-weight profit kernel gives the auxiliary reduction
of Lemma 1.2, independently of the final colouring theorem. -/
theorem auxiliaryReduction_of_boundedProfit {k r : Nat} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hBounded : UniformBoundedProfitFor r) : Reduction.AuxiliaryReductionFor k r :=
  Reduction.auxiliaryReduction_of_smallRounding hr hrk
    (finiteSmallRounding_of_realSmallRounding (realSmallRounding_of_uniformBoundedProfit hr hBounded))

/-- Proposition 3.2 in the measurable form used to produce the auxiliary
hypergraphs. -/
theorem realSmallRounding {r : Nat} (hr : 2 ≤ r) : RealSmallRoundingFor r :=
  realSmallRounding_of_uniformBoundedProfit hr
    (AlonKimAnalysis.BoundedAssembly.uniformBoundedProfitFor hr)

/-- Lemma 1.2, with no local sampler supplied as a hypothesis. -/
theorem lemmaOneTwo {k r : Nat} (hr : 2 ≤ r) (hrk : r ≤ k) :
    Reduction.AuxiliaryReductionFor k r :=
  Reduction.auxiliaryReduction_of_smallRounding hr hrk
    (finiteSmallRounding_of_realSmallRounding (realSmallRounding hr))

/-- The manuscript's real statement follows from the bounded-weight
kernel and local regular matching sampler. -/
theorem theoremOneOne_of_localKernels (k t : Nat) (ht : 1 ≤ t) (htk : t ≤ k)
    (hRegular : RegularMatchingFor (k + 1)) (hBounded : 2 ≤ t → UniformBoundedProfitFor t) :
    MainFor k t :=
  mainFor_of_rat ht <|
    Reduction.theoremOneOne_of_smallRounding k t ht htk
      (simpleUniformKahn_of_regularMatching (by omega) hRegular)
      (fun hr =>
        finiteSmallRounding_of_realSmallRounding (realSmallRounding_of_uniformBoundedProfit hr (hBounded hr)))

/-- The completed sampler and auxiliary reduction take Theorem 1.1
to the ordinary edge-colouring input on regular hypergraphs. -/
theorem theoremOneOne_of_regularMatching (k t : Nat) (ht : 1 ≤ t) (htk : t ≤ k)
    (hRegular : RegularMatchingFor (k + 1)) : MainFor k t :=
  theoremOneOne_of_localKernels k t ht htk hRegular
    (fun hr => AlonKimAnalysis.BoundedAssembly.uniformBoundedProfitFor hr)

/-- The ordinary bounded-rank colouring result of Section 2, with the
same real degree and error parameters as the manuscript. -/
theorem theoremTwoOne {k : Nat} (hk : 0 < k) : KahnFor k :=
  kahnFor_of_rat (kahn hk)

/-- Theorem 1.1 of the manuscript. The two rank constraints are exactly
the parameter constraints in the original conjecture. -/
theorem theoremOneOne (k t : Nat) (ht : 1 ≤ t) (htk : t ≤ k) : MainFor k t :=
  theoremOneOne_of_regularMatching k t ht htk (regularMatchingFor (by omega))

end AlonKim.Analysis
