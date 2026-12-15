import P.PrescribedLocalFactors_M75553
import P.DistLeOfRareResidueError_M44587

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] [DecidableEq ν] in
theorem congruent_mod_valuation.exists_root_reflection_matrix (n : ℕ) (a : V ν) : congruent_mod_valuation n a a :=
  ⟨0, by rw [torsion_card_le_degree_pow, AdjointGeneratingTriple.lattice_embedding_zero, smul_zero, sub_self]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem congruent_mod_valuation.trans {n : ℕ} {a b c : V ν} (h : congruent_mod_valuation n a b) (h' : congruent_mod_valuation n b c) :
    congruent_mod_valuation n a c := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl'⟩ := h'
  exact ⟨l + l', by rw [← sub_add_sub_cancel a b c, hl, hl', torsion_card_le_degree_pow, torsion_card_le_degree_pow, torsion_card_le_degree_pow, AdjointGeneratingTriple.weierstrass_p_add, smul_add]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem congruent_mod_valuation.congruent_of_even_modulus {n : ℕ} {a b : V ν} (hn : Even n) (h0 : n ≠ 0) (h : congruent_mod_valuation 2 a b) :
    congruent_mod_valuation n a b := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hn
  have com_109 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, torsion_card_le_degree_pow, torsion_card_le_degree_pow, AdjointGeneratingTriple.period_pair_smul_1, smul_smul]
  congr 1
  push_cast
  rw [← two_mul]
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem PhasedCongruenceEquiv.exists_torsion_index_map (γ : PhasedCongruenceEquiv ν) {M : ℕ} (hM : Even M) (h0 : M ≠ 0)
    (l : (ν → ℤ) × (ν → ℤ)) : ∃ l', γ.map (torsion_card_le_degree_pow M l) = torsion_card_le_degree_pow M l' := by
  obtain ⟨l', hl⟩ := ((γ.map_relation_iff M (torsion_card_le_degree_pow M l) 0).2 ⟨l, sub_zero _⟩).trans (γ.map_zero.congruent_of_even_modulus hM h0)
  exact ⟨l', by rwa [sub_zero] at hl⟩

theorem PhasedCongruenceEquiv.gram_form_eq_divergence_pow : ∃ γ : PhasedCongruenceEquiv ν, ∀ Ω, γ.PrescribedLocalFactors Ω Ω :=
  ⟨⟨Equiv.refl _, fun _ => 1, fun _ _ _ => Iff.rfl, congruent_mod_valuation.exists_root_reflection_matrix _ _, fun _ => norm_one,
    fun _ _ _ => one_pow _⟩, fun Ω => ⟨1, one_ne_zero, fun a => by simp, fun A => by simp⟩⟩

theorem PhasedCongruenceEquiv.exists_phase_composition (γ δ : PhasedCongruenceEquiv ν) :
    ∃ ε : PhasedCongruenceEquiv ν, ∀ Ω W Z, γ.PrescribedLocalFactors Ω W → δ.PrescribedLocalFactors W Z → ε.PrescribedLocalFactors Ω Z := by
  refine ⟨⟨γ.map.trans δ.map, fun a => γ.phase a * δ.phase (γ.map a),
    fun n a a' => (δ.map_relation_iff n _ _).trans (γ.map_relation_iff n a a'),
    ((δ.map_relation_iff 2 _ _).2 γ.map_zero).trans δ.map_zero,
    fun a => by rw [norm_mul, γ.norm_phase_eq_one_1, δ.norm_phase_eq_one_1, one_mul], fun M l hM => ?_⟩, ?_⟩
  · obtain rfl | h0 := eq_or_ne M 0
    · exact pow_zero _
    · obtain ⟨l', hl⟩ := γ.exists_torsion_index_map hM h0 l
      rw [mul_pow, hl, γ.phase_pow_eq_one M l hM, δ.phase_pow_eq_one M l' hM, one_mul]
  · rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
    refine ⟨c * d, mul_ne_zero c0 d0, fun a => ?_, fun A => ?_⟩
    · rw [h₁, k₁]
      simp only [Equiv.trans_apply]
      ring
    · rw [h₂, mul_pow, k₂]
      simp only [Equiv.trans_apply, Finset.prod_mul_distrib]
      ring

end NumberFieldEmbeddings_1
