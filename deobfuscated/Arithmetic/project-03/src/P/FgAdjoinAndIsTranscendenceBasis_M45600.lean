module
public import P.ExistsHomogeneousPowerCertificate_M95403
public import P.DerivationMemOfAlgebraic_M33784

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.relative_valuation_bound_2
open Dual IntermediateField
open scoped NNReal

variable {F : Type} [Field F] [Algebra base_field F]

theorem exists_finite_generators_for_element (K : Subfield F) (hK : adjoin base_field (K : Set F) = ⊤) (y : F) :
    ∃ C : Finset base_field, y ∈ Subfield.closure ((K : Set F) ∪ algebraMap base_field F '' C) := by
  classical
  have mono : ∀ {C C' : Finset base_field}, C ⊆ C' → Subfield.closure ((K : Set F) ∪ algebraMap base_field F '' C) ≤
      Subfield.closure ((K : Set F) ∪ algebraMap base_field F '' C') := fun h =>
    Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono (Finset.coe_subset.2 h)))
  let S : Subfield F :=
    { carrier := {y | ∃ C : Finset base_field, y ∈ Subfield.closure ((K : Set F) ∪ algebraMap base_field F '' C)}
      mul_mem' := fun ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C ∪ C', mul_mem (mono Finset.subset_union_left hC)
        (mono Finset.subset_union_right hC')⟩
      one_mem' := ⟨∅, one_mem _⟩
      add_mem' := fun ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C ∪ C', add_mem (mono Finset.subset_union_left hC)
        (mono Finset.subset_union_right hC')⟩
      zero_mem' := ⟨∅, zero_mem _⟩
      neg_mem' := fun ⟨C, hC⟩ => ⟨C, neg_mem hC⟩
      inv_mem' := fun _ ⟨C, hC⟩ => ⟨C, inv_mem hC⟩ }
  have hle : Subfield.closure (Set.range (algebraMap base_field F) ∪ (K : Set F)) ≤ S := by
    refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, rfl⟩
      exact ⟨{c}, Subfield.subset_closure (Or.inr ⟨c, by simp, rfl⟩)⟩
    · intro y hy
      exact ⟨∅, Subfield.subset_closure (Or.inl hy)⟩
  have hy : y ∈ (adjoin base_field (K : Set F)).toSubfield := by rw [hK]; trivial
  rw [adjoin_toSubfield] at hy
  exact hle hy

def regular_differential_at_valuation (v : Valuation F ℝ≥0) (K : Subfield F) (ω : Ω[F⁄base_field]) : Prop :=
  ∃ (n : ℕ) (c k : Fin n → F), (∀ i, v (c i) ≤ 1) ∧ (∀ i, k i ∈ K ∧ v (k i) ≤ 1) ∧
    ω = ∑ i, c i • KaehlerDifferential.D base_field F (k i)

section regular_differential_at_valuation
variable {v : Valuation F ℝ≥0} {K : Subfield F}

theorem regular_differential_at_valuation.exists_bounded_local_ideal_expansion : regular_differential_at_valuation v K 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

theorem regular_differential_at_valuation.weight_parity_of_finite_steps {k : F} (hk : k ∈ K) (wed_100 : v k ≤ 1) :
    regular_differential_at_valuation v K (KaehlerDifferential.D base_field F k) :=
  ⟨1, fun _ => 1, fun _ => k, fun _ => by simp, fun _ => ⟨hk, wed_100⟩, by simp⟩

theorem regular_differential_at_valuation.add {ω ω' : Ω[F⁄base_field]} (h : regular_differential_at_valuation v K ω) (h' : regular_differential_at_valuation v K ω') :
    regular_differential_at_valuation v K (ω + ω') := by
  obtain ⟨n, c, k, hc, hk, rfl⟩ := h
  obtain ⟨n', c', k', hc', hk', rfl⟩ := h'
  refine ⟨n + n', Fin.append c c', Fin.append k k', fun i => ?_, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hc, hc']
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hk, hk']
  · simp [Fin.sum_univ_add]

theorem regular_differential_at_valuation.smul {ω : Ω[F⁄base_field]} {a : F} (ha : v a ≤ 1) (h : regular_differential_at_valuation v K ω) :
    regular_differential_at_valuation v K (a • ω) := by
  obtain ⟨n, c, k, hc, hk, rfl⟩ := h
  refine ⟨n, fun i => a * c i, k, fun i => ?_, hk, ?_⟩
  · rw [v.map_mul]; exact mul_le_one₀ ha zero_le' (hc i)
  · simp [Finset.smul_sum, mul_smul]

theorem regular_differential_at_valuation.fg_adjoin_and_is_transcendence_basis {ω ω' : Ω[F⁄base_field]} (h : regular_differential_at_valuation v K ω) (h' : regular_differential_at_valuation v K ω') :
    regular_differential_at_valuation v K (ω - ω') := by
  rw [sub_eq_add_neg, ← neg_one_smul F ω']
  exact h.add (h'.smul (by simp))

theorem valuation_bound_of_adjoin {L' : Subfield base_field} {y : F}
    (hy : y ∈ Subring.closure ((AlgHom.id base_field F) '' {x ∈ K | v (AlgHom.id base_field F x) ≤ 1} ∪
      (Algebra.ofId base_field F) '' {c ∈ L' | v (Algebra.ofId base_field F c) ≤ 1})) :
    v y ≤ 1 ∧ regular_differential_at_valuation v K (KaehlerDifferential.D base_field F y) := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨x, ⟨hxK, hxv⟩, rfl⟩ | ⟨c, ⟨-, h_le_1258⟩, rfl⟩
    · simp only [AlgHom.id_apply] at hxv ⊢
      exact ⟨hxv, regular_differential_at_valuation.weight_parity_of_finite_steps hxK hxv⟩
    · simp only [Algebra.ofId_apply] at h_le_1258 ⊢
      exact ⟨h_le_1258, by rw [Derivation.map_algebraMap]; exact regular_differential_at_valuation.exists_bounded_local_ideal_expansion⟩
  | zero => exact ⟨by simp, by rw [map_zero]; exact regular_differential_at_valuation.exists_bounded_local_ideal_expansion⟩
  | one => exact ⟨by simp, by rw [Derivation.map_one_eq_zero]; exact regular_differential_at_valuation.exists_bounded_local_ideal_expansion⟩
  | add x y _ _ hx hy =>
    exact ⟨(v.map_add x y).trans (max_le hx.1 hy.1), by rw [map_add]; exact hx.2.add hy.2⟩
  | neg x _ hx =>
    exact ⟨by rw [v.map_neg]; exact hx.1, by rw [map_neg, ← neg_one_smul F]; exact hx.2.smul (by simp)⟩
  | mul x y _ _ hx hy =>
    refine ⟨by rw [v.map_mul]; exact mul_le_one₀ hx.1 zero_le' hy.1, ?_⟩
    rw [Derivation.leibniz]
    exact (hy.2.smul hx.1).add (hx.2.smul hy.1)

end regular_differential_at_valuation

theorem valuation_det_le_one (v : Valuation F ℝ≥0) {g : ℕ} (a : Matrix (Fin g) (Fin g) F)
    (h : ∀ i j, v (a i j) ≤ 1) : v a.det ≤ 1 := by
  rw [Matrix.det_apply]
  refine v.map_sum_le fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs] <;>
    simp only [one_smul, Units.neg_smul, Valuation.map_neg, map_prod] <;>
    exact Finset.prod_le_one fun i _ => h _ _

theorem exists_one_le_valuation_of_sum_eq_one (v : Valuation F ℝ≥0) {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∑ i ∈ s, f i = 1) : ∃ i ∈ s, 1 ≤ v (f i) := by
  by_contra eva_108
  push_neg at eva_108
  have := v.map_sum_lt one_ne_zero eva_108
  rw [h, v.map_one] at this
  exact lt_irrefl _ this

theorem gram_form_eq_smul_one {g : ℕ} (φ : F) (x : Fin g → F) : gram_form_eq_quadratic_of_sum base_field φ x = φ • gram_form_eq_quadratic_of_sum base_field 1 x := by
  simp [gram_form_eq_quadratic_of_sum]

theorem relative_valuation_of_extension (facts : WittCoordinateRelations) (h_loc_6968 : laurent_embedding_valuation_comparison) (hA : exists_larger_subfield_containing_finset) (hD : exists_subfield_element_of_coordinate_data) :
    relative_valuation_bound_2 := by
  intro F _ _ s v g φ x L K π t hL h_mem_518 hLK h_loc_9611 hadj h_loc_7227 hxK hx hφ hnorm
  classical
  unfold PrimePowerFiberScaling at h_loc_9611
  obtain ⟨h_loc_5752, T, ψ, hT, complex_function_pairing, rfl⟩ := hnorm
  have hconst : ∀ c, v (algebraMap base_field F c) = s.v c := h_loc_5752.const
  have h_loc_16883 : PrimePowerFiberScaling s s.v L π := by
    refine ⟨h_mem_518, h_loc_9611.2.1, h_loc_9611.2.2.1, fun c hc hc0 => ?_⟩
    obtain ⟨n, hn⟩ := h_loc_9611.2.2.2 _ (hLK c hc) ((map_ne_zero (algebraMap base_field F)).2 hc0)
    exact ⟨n, by rw [← hconst]; exact hn⟩
  choose C hC using fun j => exists_finite_generators_for_element K hadj (T j)
  obtain ⟨L', π', h_mem_1872, h_le_1385, h_le_6124⟩ := hA s L π (Finset.univ.biUnion C) h_loc_16883
  have h_loc_12464 : valuation_compatible s v := by
    refine ⟨hconst, fun y => ?_⟩
    obtain ⟨K₀, π₀, hy, -, -, -, hK₀⟩ := h_loc_5752.level {y}
    by_cases hy0 : y = 0
    · exact ⟨0, by simp [hy0]⟩
    obtain ⟨n, hn⟩ := hK₀ y (hy (Finset.mem_coe.2 (Finset.mem_singleton_self y))) hy0
    exact ⟨π₀ ^ n, by rw [hn, map_zpow₀]⟩
  have hme_109 : IndependentTriple s v (AlgHom.id base_field F) (Algebra.ofId base_field F) := by
    intro n y hy e
    have := hy e
    simp only [AlgHom.id_apply, Algebra.ofId_apply, hconst] at this ⊢
    rw [← this]
    congr 1
    simp [Algebra.smul_def, mul_comm]
  have ha : map_of_equiv_add_smul v (AlgHom.id base_field F) = v := Valuation.ext fun _ => rfl
  have hb : map_of_equiv_add_smul v (Algebra.ofId base_field F) = s.v := Valuation.ext fun c => hconst c
  obtain ⟨-, h_loc_19293⟩ := h_loc_6968 F base_field F (AlgHom.id base_field F) (Algebra.ofId base_field F) s v h_loc_12464 L K L' π π' hme_109 hL h_mem_518
    hLK (fun c hc => h_mem_1872 hc) (by rw [ha]; exact h_loc_9611) (by rw [hb]; exact h_le_6124)
  have hlo_136 : ∀ j, regular_differential_at_valuation v K (KaehlerDifferential.D base_field F (T j)) := by
    intro j
    have hmem : T j ∈ Subfield.closure ((AlgHom.id base_field F) '' K ∪ (Algebra.ofId base_field F) '' L') := by
      refine Subfield.closure_mono (Set.union_subset_union ?_ ?_) (hC j)
      · intro y hy; exact ⟨y, hy, rfl⟩
      · rintro _ ⟨c, hc, rfl⟩
        exact ⟨c, h_le_1385 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hc⟩), rfl⟩
    obtain ⟨p, hp, q, hq, tangent_size_one_of_height_axioms, hpq⟩ := h_loc_19293 (T j) hmem (hT.mem j)
    have hp' := valuation_bound_of_adjoin hp
    have hq' := valuation_bound_of_adjoin hq
    have tan_101 : q ≠ 0 := fun h => by simp [h] at tangent_size_one_of_height_axioms
    have hD : KaehlerDifferential.D base_field F (T j) =
        q⁻¹ • (KaehlerDifferential.D base_field F p - T j • KaehlerDifferential.D base_field F q) := by
      rw [← hpq, Derivation.leibniz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ tan_101, one_smul]
    rw [hD]
    exact (hp'.2.fg_adjoin_and_is_transcendence_basis (hq'.2.smul (hT.mem j))).smul (by rw [map_inv₀, tangent_size_one_of_height_axioms, inv_one])
  choose n c k hc hk h_loc_10976 using hlo_136
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : gram_form_eq_quadratic_of_sum base_field 1 T = ∑ r : (∀ j, Fin (n j)), (∏ j, c j (r j)) • gram_form_eq_quadratic_of_sum base_field 1 (fun j => k j (r j)) := by
    simp only [gram_form_eq_quadratic_of_sum, one_smul]
    rw [show (fun i => KaehlerDifferential.D base_field F (T i)) =
      fun i => ∑ m, c i m • KaehlerDifferential.D base_field F (k i m) from funext h_loc_10976]
    have key := (exteriorPower.ιMulti F g (M := Ω[F⁄base_field])).toMultilinearMap.map_sum
      (fun i m => c i m • KaehlerDifferential.D base_field F (k i m))
    simp only [AlternatingMap.coe_multilinearMap] at key
    rw [key]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact (exteriorPower.ιMulti F g (M := Ω[F⁄base_field])).toMultilinearMap.map_smul_univ _ _
  have h_loc_2086 : ∀ r : (∀ j, Fin (n j)), ∃ J : F, v J ≤ 1 ∧
      gram_form_eq_quadratic_of_sum base_field 1 (fun j => k j (r j)) = J • gram_form_eq_quadratic_of_sum base_field 1 T := by
    intro r
    choose a ha h_loc_21159 using fun i => hT.span (k i (r i)) (hk i (r i)).2
    refine ⟨(Matrix.of a).det, valuation_det_le_one v _ fun i j => ha i j, ?_⟩
    rw [(facts.dual_intermediate_valuation_restriction base_field F g T).1 1 _ (Matrix.of a) h_loc_21159, one_mul, gram_form_eq_smul_one]
  choose J h_lt_451 blo_104 using h_loc_2086
  have h1 : gram_form_eq_quadratic_of_sum base_field 1 T ≠ 0 := (facts.dual_intermediate_valuation_restriction base_field F g T).2.1.1 hT.basis.1
  have hsum : ∑ r, (∏ j, c j (r j)) * J r = 1 := by
    have h2 : gram_form_eq_quadratic_of_sum base_field 1 T = (∑ r, (∏ j, c j (r j)) * J r) • gram_form_eq_quadratic_of_sum base_field 1 T := by
      conv_lhs => rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
      simp only [blo_104, smul_smul, Finset.sum_smul]
    have h3 : (1 - ∑ r, (∏ j, c j (r j)) * J r) • gram_form_eq_quadratic_of_sum base_field 1 T = 0 := by
      rw [sub_smul, one_smul, ← h2, sub_self]
    exact (sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right h1)).symm
  obtain ⟨r, -, hr⟩ := exists_one_le_valuation_of_sum_eq_one v Finset.univ _ hsum
  have h_loc_12550 : v (J r) = 1 := by
    refine le_antisymm (h_lt_451 r) (hr.trans ?_)
    rw [v.map_mul]
    refine mul_le_of_le_one_left zero_le' ?_
    rw [map_prod]
    exact Finset.prod_le_one fun j _ => hc j (r j)
  have h_loc_16021 : J r ≠ 0 := fun h => by simp [h] at h_loc_12550
  have hf1 : gram_form_eq_quadratic_of_sum base_field 1 (fun j => k j (r j)) ≠ 0 := by rw [blo_104 r]; exact smul_ne_zero h_loc_16021 h1
  have hfb : Dua_100 base_field (fun j => k j (r j)) :=
    ((facts.dual_intermediate_valuation_restriction base_field F g x).2.2 hx).2.1 _ ((facts.dual_intermediate_valuation_restriction base_field F g _).2.1.2 hf1)
  obtain ⟨ψ', h_arg_10064, hψ'⟩ := hD facts.dual_intermediate_valuation_restriction facts.dual_valued_subfield_condition F K g φ x (fun j => k j (r j)) h_loc_7227 hxK
    (fun j => (hk j (r j)).1) hfb
  have hT' : gram_form_eq_quadratic_of_sum base_field φ x = gram_form_eq_quadratic_of_sum base_field (ψ / J r) (fun j => k j (r j)) := by
    rw [complex_function_pairing, gram_form_eq_smul_one ψ T, gram_form_eq_smul_one (ψ / J r), blo_104 r, smul_smul, div_mul_cancel₀ _ h_loc_16021]
  have h_loc_20088 : ψ' = ψ / J r := (((facts.dual_intermediate_valuation_restriction base_field F g _).2.2 hfb).1 (gram_form_eq_quadratic_of_sum base_field φ x)).unique hψ' hT'
  have hx1 : gram_form_eq_quadratic_of_sum base_field 1 x ≠ 0 := (facts.dual_intermediate_valuation_restriction base_field F g x).2.1.1 hx.1
  have h_ne_zero_739 : ψ' ≠ 0 := by
    rintro h0
    rw [h0, gram_form_eq_smul_one (0 : F), zero_smul, gram_form_eq_smul_one φ x] at hψ'
    exact smul_ne_zero hφ hx1 hψ'
  obtain ⟨m, hm⟩ := h_loc_9611.2.2.2 ψ' h_arg_10064 h_ne_zero_739
  refine ⟨m, ?_⟩
  rw [← hm, h_loc_20088, map_div₀, h_loc_12550, div_one]

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.relative_valuation_bound_2

namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39

public theorem valued_intermediate_ring_property : ring_extension_property := fun facts h_loc_6968 =>
  relative_valuation_bound_2.relative_valuation_of_extension facts h_loc_6968 relative_valuation_bound_2.finite_set_valuation_criterion relative_valuation_bound_2.field_algebra_property_11

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
