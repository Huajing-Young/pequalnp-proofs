import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

theorem PEqualNP.Outside.L_meta_73235 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620391 (5 * i.val + j.val)) C := by
  refine ⟨⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [11, 16]⟩,
    ⟨.or, [6, 17]⟩,
    ⟨.or, [5, 18]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, List.mem_cons, Set.mem_insert_iff]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide
  · decide

