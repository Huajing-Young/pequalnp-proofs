import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_134525 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24724971 (5 * i.val + j.val)) C := by
  refine ⟨⟨[
    ⟨.or, [1, 5]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [11]⟩,
    ⟨.and, [10, 12]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [2, 8]⟩,
    ⟨.not, [15]⟩, ⟨.and, [14, 16]⟩, ⟨.and, [0, 8]⟩,
    ⟨.or, [2, 3]⟩, ⟨.and, [9, 19]⟩, ⟨.or, [18, 20]⟩,
    ⟨.or, [17, 21]⟩, ⟨.or, [13, 22]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, List.mem_cons, Set.mem_insert_iff]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide
  · decide
