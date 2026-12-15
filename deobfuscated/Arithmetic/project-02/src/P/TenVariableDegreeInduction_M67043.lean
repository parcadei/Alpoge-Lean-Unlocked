import P.CutOutInWeight_M09808
import P.ResidueCongrMul_M50120

namespace w_arith.IntermediateFieldIndependence_2.Pair.FinsuppSpan

open Module

section Rank
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

theorem finrank_map_add_inf_ker_2 (f : V →ₗ[k] V') (S : Submodule k V) [FiniteDimensional k S] :
    finrank k (S.map f) + finrank k (LinearMap.ker f ⊓ S : Submodule k V) = finrank k S := by
  have h1 := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h1
  have h2 : (LinearMap.ker (f.domRestrict S)).map S.subtype = LinearMap.ker f ⊓ S := by
    rw [LinearMap.domRestrict, LinearMap.ker_comp, Submodule.map_comap_subtype, inf_comm]
  rw [← h2, Submodule.finrank_map_subtype_eq]
  exact h1

theorem finrank_map_add_le_of_le (f : V →ₗ[k] V') {T W : Submodule k V} [FiniteDimensional k W]
    (h : T ≤ W) :
    finrank k (W.map f) + finrank k T ≤ finrank k W + finrank k (T.map f) := by
  have : FiniteDimensional k T := Submodule.finiteDimensional_of_le h
  have hW := finrank_map_add_inf_ker_2 f W
  have hT := finrank_map_add_inf_ker_2 f T
  have : FiniteDimensional k (LinearMap.ker f ⊓ W : Submodule k V) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have hm := Submodule.finrank_mono (inf_le_inf_left (LinearMap.ker f) h)
  omega

end Rank

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem map_fst_pow (V : Submodule k (F × F')) (n : ℕ) :
    (V ^ n).map (LinearMap.fst k F F') = V.map (LinearMap.fst k F F') ^ n :=
  Submodule.map_pow V (AlgHom.fst k F F') n

theorem map_snd_pow (V : Submodule k (F × F')) (n : ℕ) :
    (V ^ n).map (LinearMap.snd k F F') = V.map (LinearMap.snd k F F') ^ n :=
  Submodule.map_pow V (AlgHom.snd k F F') n

theorem map_fst_mul (V W : Submodule k (F × F')) :
    (V * W).map (LinearMap.fst k F F') =
      V.map (LinearMap.fst k F F') * W.map (LinearMap.fst k F F') :=
  Submodule.map_mul V W (AlgHom.fst k F F')

theorem map_snd_mul (V W : Submodule k (F × F')) :
    (V * W).map (LinearMap.snd k F F') =
      V.map (LinearMap.snd k F F') * W.map (LinearMap.snd k F F') :=
  Submodule.map_mul V W (AlgHom.snd k F F')

theorem paired_frame_mono {X : Frame k F} {X' : Frame k F'} {g : ℕ} {U V : Submodule k (F × F')}
    (blo_104 : PairedFrameCondition X X' g U) (h : V ≤ U) : PairedFrameCondition X X' g V :=
  ⟨blo_104.prime_matrix_condition_of_siegel_geometry, blo_104.exists_uniform_weight_relation, h.trans blo_104.le, fun u hu => blo_104.inj u (h hu)⟩

theorem finite_dimensional_of_paired_frame [IsCurveFunctionField k F] (hL : Bou_101) {X : Frame k F} {X' : Frame k F'} {g : ℕ}
    {U : Submodule k (F × F')} (blo_104 : PairedFrameCondition X X' g U) : FiniteDimensional k U := by
  have : FiniteDimensional k (X.R 2 0) := hL.field_algebra_condition_18 k F _
  let f : U →ₗ[k] X.R 2 0 := ((LinearMap.fst k F F').domRestrict U).codRestrict (X.R 2 0)
    fun u => (blo_104.le u.2).1
  refine Module.Finite.of_injective f ?_
  intro u v huv
  have h1 : (u : F × F').1 = (v : F × F').1 := congrArg Subtype.val huv
  have h2 := blo_104.inj ((u : F × F') - v) (U.sub_mem u.2 v.2) (Or.inl (by simp [h1]))
  exact Subtype.ext (sub_eq_zero.mp h2)

theorem ten_variable_degree_induction (hS : SiegelGeneratorStep) [IsCurveFunctionField k F] [IsCurveFunctionField k F'] {X : Frame k F} {X' : Frame k F'} {g : ℕ} :
    ∀ (a : ℕ) (U : Submodule k (F × F')) (E : CartierDivisor k F) (E' : CartierDivisor k F'), PairedFrameCondition X X' g U →
      finrank k U = 2 * g + 1 + a → U.map (LinearMap.fst k F F') ≤ galois_double_theta_translate k E →
      IndependentTriple (U.map (LinearMap.snd k F F')) E' →
      ∃ V ≤ U, ∃ E₁ : CartierDivisor k F, finrank k V = 2 * g + 1 ∧ E₁.finrank_adjoin_le_card_of_galois_labels + a = E.finrank_adjoin_le_card_of_galois_labels ∧
        V.map (LinearMap.fst k F F') ≤ galois_double_theta_translate k E₁ ∧ IndependentTriple (V.map (LinearMap.snd k F F')) E' := by
  intro a
  induction a with
  | zero => exact fun U E E' _ hU hE hle_121 => ⟨U, le_rfl, E, by simpa using hU, by simp, hE, hle_121⟩
  | succ a ih =>
    intro U E E' blo_104 hU hE hle_121
    obtain ⟨U₁, hU₁, E₁, hd, exists_weighted_homogeneous_monic_relation, h_loc_9427, h_arg_5834⟩ := hS k F F' X X' g U blo_104 (by omega) E E' hE hle_121
    obtain ⟨V, hV, E₂, h1, h2, h3, h4⟩ := ih U₁ E₁ E' (paired_frame_mono blo_104 hU₁) (by omega) h_loc_9427 h_arg_5834
    exact ⟨V, hV.trans hU₁, E₂, h1, by push_cast; omega, h3, h4⟩

theorem mul_le_divisor_space_add [IsCurveFunctionField k F] (hL : Bou_101) (A B : CartierDivisor k F) :
    galois_double_theta_translate k A * galois_double_theta_translate k B ≤ galois_double_theta_translate k (A + B) := by
  rw [Submodule.mul_le]
  intro f hf h hh
  rw [hL.algebraic_extension_condition_1 k F] at hf hh ⊢
  intro P
  exact P.place_order_antitone (by rw [Finsupp.add_apply]; omega) (P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (hf P) (hh P))

theorem pow_le_divisor_space_nsmul [IsCurveFunctionField k F] (hL : Bou_101) (A : CartierDivisor k F) (n : ℕ) :
    galois_double_theta_translate k A ^ n ≤ galois_double_theta_translate k ((n : ℤ) • A) := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using constant_mem_zero_divisor_space (F := F) hL.algebraic_extension_condition_1 hL.field_algebra_condition (1 : k)
  | succ n ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ((mul_le_divisor_space_add hL _ _).trans (le_of_eq ?_))
    congr 1
    push_cast
    rw [add_smul, one_smul]

theorem finrank_divisor_le_base_change [IsCurveFunctionField k F] (hL : Bou_101) (D : CartierDivisor k F) :
    (finrank k (galois_double_theta_translate k D) : ℤ) ≤ max (D.finrank_adjoin_le_card_of_galois_labels + 1) 0 := by
  rcases lt_or_ge D.finrank_adjoin_le_card_of_galois_labels 0 with h | h
  · rw [hL.field_algebra_compatibility k F D h]
    simp
  · exact (hL.field_algebra_condition_13 k F D h).trans (le_max_left _ _)

end w_arith.IntermediateFieldIndependence_2.Pair.FinsuppSpan
