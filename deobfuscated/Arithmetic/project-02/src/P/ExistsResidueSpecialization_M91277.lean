import P.ExistsRingModelOfGaloisRatFunc_M69287

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

namespace dedekind_absolute_value
open IsDedekindDomain

section admissible_support_index
variable {O : Type} [CommRing O] (G₀ : O[X])

def exists_hermitian_quadratic_potential : O[X][X] := X ^ 2 - C G₀

variable {M : Type} [CommRing M] (i : O →+* M) (t z : M)

def lift (h : z ^ 2 = eval₂ i t G₀) : AdjoinRoot (exists_hermitian_quadratic_potential G₀) →+* M :=
  AdjoinRoot.lift (eval₂RingHom i t) z (by simp [exists_hermitian_quadratic_potential, h])

lemma lift_mk_linear (h : z ^ 2 = eval₂ i t G₀) (P Q : O[X]) :
    lift G₀ i t z h (AdjoinRoot.mk _ (C P + C Q * X)) = eval₂ i t P + eval₂ i t Q * z := by
  simp [lift]

lemma exists_compatible_lift (h : z ^ 2 = eval₂ i t G₀) (P : O[X]) :
    lift G₀ i t z h (AdjoinRoot.of _ P) = eval₂ i t P := by
  simp [lift]

lemma lift_root_eq (h : z ^ 2 = eval₂ i t G₀) : lift G₀ i t z h (AdjoinRoot.root _) = z := by
  simp [lift]

lemma monic_quadratic_auxiliary_polynomial : (exists_hermitian_quadratic_potential G₀).Monic := monic_X_pow_sub_C _ two_ne_zero

variable [Nontrivial O]

lemma quadratic_relation_nat_degree : (exists_hermitian_quadratic_potential G₀).natDegree = 2 := natDegree_X_pow_sub_C

lemma differential_cover_transform (r : AdjoinRoot (exists_hermitian_quadratic_potential G₀)) :
    ∃ P Q : O[X], r = AdjoinRoot.mk _ (C P + C Q * X) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
  refine ⟨(p %ₘ exists_hermitian_quadratic_potential G₀).coeff 0, (p %ₘ exists_hermitian_quadratic_potential G₀).coeff 1, ?_⟩
  have eva_108 : exists_hermitian_quadratic_potential G₀ ≠ 1 := by
    intro h; have := quadratic_relation_nat_degree G₀; rw [h] at this; simp at this
  have exists_weighted_homogeneous_monic_relation : (p %ₘ exists_hermitian_quadratic_potential G₀).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt p (monic_quadratic_auxiliary_polynomial G₀) eva_108
    rw [quadratic_relation_nat_degree] at this; omega
  have h2 := eq_X_add_C_of_natDegree_le_one exists_weighted_homogeneous_monic_relation
  rw [add_comm, ← h2, AdjoinRoot.mk_eq_mk]
  refine ⟨p /ₘ exists_hermitian_quadratic_potential G₀, ?_⟩
  have := modByMonic_add_div p (exists_hermitian_quadratic_potential G₀)
  linear_combination (-1 : O[X][X]) * this

end admissible_support_index

section Loc
variable {R K L : Type} [CommRing R] [Field K] [Field L] (φ : R →+* K) (ψ : R →+* L)

def fg_adjoin_and_is_transcendence_basis : Subring K where
  carrier := {f | ∃ a b, ψ b ≠ 0 ∧ f * φ b = φ a}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro f f' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * b' + a' * b, b * b', by simp [hb, hb'], ?_⟩
    simp only [map_add, map_mul]; linear_combination (φ b') * h + (φ b) * h'
  mul_mem' := by
    rintro f f' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * a', b * b', by simp [hb, hb'], ?_⟩
    simp only [map_mul]; linear_combination (f' * φ b') * h + φ a * h'
  neg_mem' := by
    rintro f ⟨a, b, hb, h⟩
    exact ⟨-a, b, hb, by simp only [map_neg]; linear_combination -h⟩

variable {φ ψ} (com_102 : ∀ f : K, f ∈ fg_adjoin_and_is_transcendence_basis φ ψ ∨ f⁻¹ ∈ fg_adjoin_and_is_transcendence_basis φ ψ)

def comp_sub_1 : ValuationSubring K := { fg_adjoin_and_is_transcendence_basis φ ψ with mem_or_inv_mem' := com_102 }

lemma mem_fraction_image_iff {f : K} : f ∈ comp_sub_1 com_102 ↔ ∃ a b, ψ b ≠ 0 ∧ f * φ b = φ a := Iff.rfl

def parity_component (f : comp_sub_1 com_102) : L :=
  ψ ((mem_fraction_image_iff com_102).1 f.2).choose / ψ ((mem_fraction_image_iff com_102).1 f.2).choose_spec.choose

variable (hφ : Function.Injective φ)
include hφ

lemma linear_form_sum_cancel {f : K} {a b a' b' : R} (hb : ψ b ≠ 0) (h : f * φ b = φ a) (hb' : ψ b' ≠ 0)
    (h' : f * φ b' = φ a') : ψ a / ψ b = ψ a' / ψ b' := by
  have : a * b' = a' * b := hφ (by simp only [map_mul, ← h, ← h']; ring)
  rw [div_eq_div_iff hb hb', ← map_mul, this, map_mul]

lemma lie_representation_comparison (f : comp_sub_1 com_102) {a b : R} (hb : ψ b ≠ 0) (h : f.1 * φ b = φ a) :
    parity_component com_102 f = ψ a / ψ b := by
  have hs := ((mem_fraction_image_iff com_102).1 f.2).choose_spec.choose_spec
  exact linear_form_sum_cancel hφ hs.1 hs.2 hb h

def lie_representation_of_adjoint_generation : comp_sub_1 com_102 →+* L where
  toFun := parity_component com_102
  map_one' := by rw [lie_representation_comparison com_102 hφ 1 (a := 1) (b := 1) (by simp) (by simp)]; simp
  map_zero' := by rw [lie_representation_comparison com_102 hφ 0 (a := 0) (b := 1) (by simp) (by simp)]; simp
  map_mul' f f' := by
    obtain ⟨a, b, hb, h⟩ := (mem_fraction_image_iff com_102).1 f.2
    obtain ⟨a', b', hb', h'⟩ := (mem_fraction_image_iff com_102).1 f'.2
    rw [lie_representation_comparison com_102 hφ f hb h, lie_representation_comparison com_102 hφ f' hb' h',
      lie_representation_comparison com_102 hφ (f * f') (a := a * a') (b := b * b') (by simp [hb, hb'])
        (by simp only [map_mul, MulMemClass.coe_mul]
            linear_combination (f'.1 * φ b') * h + φ a * h')]
    rw [map_mul, map_mul, mul_div_mul_comm]
  map_add' f f' := by
    obtain ⟨a, b, hb, h⟩ := (mem_fraction_image_iff com_102).1 f.2
    obtain ⟨a', b', hb', h'⟩ := (mem_fraction_image_iff com_102).1 f'.2
    rw [lie_representation_comparison com_102 hφ f hb h, lie_representation_comparison com_102 hφ f' hb' h',
      lie_representation_comparison com_102 hφ (f + f') (a := a * b' + a' * b) (b := b * b') (by simp [hb, hb'])
        (by simp only [map_mul, map_add, AddMemClass.coe_add]
            linear_combination (φ b') * h + (φ b) * h')]
    rw [div_add_div _ _ hb hb']; simp only [map_add, map_mul]; ring

lemma induced_map_apply_image (a : R) (hm : φ a ∈ comp_sub_1 com_102) : lie_representation_of_adjoint_generation com_102 hφ ⟨φ a, hm⟩ = ψ a := by
  change parity_component com_102 _ = _
  rw [lie_representation_comparison com_102 hφ _ (a := a) (b := 1) (by simp) (by simp)]; simp

lemma matrix_reduction_mul_inv (ℓ : L) (hℓ : ℓ ∈ (lie_representation_of_adjoint_generation com_102 hφ).range) : ℓ⁻¹ ∈ (lie_representation_of_adjoint_generation com_102 hφ).range := by
  obtain ⟨f, rfl⟩ := hℓ
  obtain ⟨a, b, hb, h⟩ := (mem_fraction_image_iff com_102).1 f.2
  change (parity_component com_102 f)⁻¹ ∈ _
  rw [lie_representation_comparison com_102 hφ f hb h]
  by_cases ha : ψ a = 0
  · rw [ha, zero_div, inv_zero]; exact zero_mem _
  have hφa : φ a ≠ 0 := fun h0 => ha (by rw [hφ (h0.trans (map_zero φ).symm), map_zero])
  have hm : φ b / φ a ∈ comp_sub_1 com_102 := (mem_fraction_image_iff com_102).2 ⟨b, a, ha, div_mul_cancel₀ _ hφa⟩
  refine ⟨⟨_, hm⟩, ?_⟩
  change parity_component com_102 _ = _
  rw [lie_representation_comparison com_102 hφ _ ha (div_mul_cancel₀ _ hφa), inv_div]

end Loc

section Place_1
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)

abbrev ring : ValuationSubring F := w.maximalIdeal.valuationSubringAtPrime F

lemma mem_of_valuation_tests (a : F) : a ∈ ring w ↔ w a ≤ 1 := by
  have : w a ≤ 1 ↔ w.maximalIdeal.valuation F a ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_le_one]
    exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)
  rw [this, ring, HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  exact Valuation.mem_valuationSubring_iff _ _

abbrev residue_intermediate_field : Type := IsLocalRing.ResidueField (ring w)

instance : Finite (residue_intermediate_field w) := by
  have : Finite (𝓞 F ⧸ w.maximalIdeal.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient w.maximalIdeal.ne_bot
  exact Finite.of_equiv _
    (IsLocalization.AtPrime.equivQuotMaximalIdeal w.maximalIdeal.asIdeal (ring w)).toEquiv

abbrev exists_residue_specialization : ring w →+* residue_intermediate_field w := IsLocalRing.residue _

lemma residue_zero_iff_lt_one (a : ring w) : exists_residue_specialization w a = 0 ↔ w a.1 < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff]
  have h1 := (ring w).mem_nonunits_iff_exists_mem_maximalIdeal (a := a.1)
  rw [(ring w).mem_nonunits_iff_or, mem_of_valuation_tests] at h1
  by_cases h0 : a.1 = 0
  · have : a = 0 := Subtype.ext h0
    simp [this]
  have hpos : 0 < w a.1 := FinitePlace.pos_iff.2 h0
  rw [map_inv₀, not_le, one_lt_inv₀ hpos] at h1
  constructor
  · intro h
    rcases h1.2 ⟨a.2, h⟩ with h2 | h2
    · exact absurd h2 h0
    · exact h2
  · intro h
    obtain ⟨_, hm⟩ := h1.1 (Or.inr h)
    exact hm

lemma exists_normalized_polynomial_family (p q : F[X]) (h : p ≠ 0 ∨ q ≠ 0) : ∃ c : F, c ≠ 0 ∧ ∃ P Q : (ring w)[X],
    p = C c * P.map (ring w).subtype ∧ q = C c * Q.map (ring w).subtype ∧
      (P.map (exists_residue_specialization w) ≠ 0 ∨ Q.map (exists_residue_specialization w) ≠ 0) := by
  classical
  have eva_108 : (p.coeffs ∪ q.coeffs).Nonempty := by
    rcases h with h | h
    · exact (coeffs_nonempty_iff.2 h).mono Finset.subset_union_left
    · exact (coeffs_nonempty_iff.2 h).mono Finset.subset_union_right
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image _ (fun d => w d) eva_108
  have hc0 : c ≠ 0 := by
    rcases Finset.mem_union.1 hc with hc | hc <;>
    · obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hc; exact mem_support_iff.1 hn
  have hwc : 0 < w c := FinitePlace.pos_iff.2 hc0
  have hbound : ∀ r : F[X], (∀ n, r.coeff n ≠ 0 → r.coeff n ∈ p.coeffs ∪ q.coeffs) →
      ((C c⁻¹ * r).coeffs : Set F) ⊆ (ring w).toSubring := by
    intro r hr d hd
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hd
    rw [coeff_C_mul]
    have : r.coeff n ≠ 0 := by intro h0; apply mem_support_iff.1 hn; rw [coeff_C_mul, h0, mul_zero]
    change _ ∈ ring w
    rw [mem_of_valuation_tests, map_mul, map_inv₀, inv_mul_le_iff₀ hwc, mul_one]
    exact hmax _ (hr n this)
  have hp := hbound p (fun n hn => Finset.mem_union_left _ (coeff_mem_coeffs hn))
  have hq := hbound q (fun n hn => Finset.mem_union_right _ (coeff_mem_coeffs hn))
  have back : ∀ r : F[X], r = C c * (C c⁻¹ * r) := fun r => by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, one_mul]
  have one : ∀ (r : F[X]) (hr : ((C c⁻¹ * r).coeffs : Set F) ⊆ (ring w).toSubring) (n : ℕ),
      c = r.coeff n → ((C c⁻¹ * r).toSubring _ hr).map (exists_residue_specialization w) ≠ 0 := by
    intro r hr n hn h0
    have h1 : ((C c⁻¹ * r).toSubring _ hr).coeff n = 1 :=
      Subtype.ext (by rw [coeff_toSubring, coeff_C_mul, ← hn, inv_mul_cancel₀ hc0]; rfl)
    have := congrArg (fun P => P.coeff n) h0
    simp only [coeff_map, coeff_zero] at this
    rw [h1, map_one] at this
    exact one_ne_zero this
  refine ⟨c, hc0, (C c⁻¹ * p).toSubring _ hp, (C c⁻¹ * q).toSubring _ hq, ?_, ?_, ?_⟩
  · exact (back p).trans (congrArg _ (map_toSubring _ _ hp).symm)
  · exact (back q).trans (congrArg _ (map_toSubring _ _ hq).symm)
  · rcases Finset.mem_union.1 hc with hc' | hc'
    · obtain ⟨n, -, hn⟩ := mem_coeffs_iff.1 hc'
      exact Or.inl (one p hp n hn)
    · obtain ⟨n, -, hn⟩ := mem_coeffs_iff.1 hc'
      exact Or.inr (one q hq n hn)

end Place_1

lemma witt_transform_eq_symbol {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (t : B) (G : ℤ[X]) :
    eval₂ f t (G.map (Int.castRingHom A)) = eval₂ (Int.castRingHom B) t G := by
  rw [eval₂_map]; congr 1; exact RingHom.ext_int _ _

theorem prime_specialization_of_uniformizer : global_height_of_slope_comparison := by
  intro b F K _ _ _ _ G N x y w hG hN hH
  have definable_exists_1 := b.intermediate_field_eq
  have exists_spanning_field_generators := b.normal
  have hNF : (N : F) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hN; exact zero_ne_one hN
  obtain ⟨h_loc_7101, h_loc_21186, h_loc_23264⟩ := hG F hNF
  have h_loc_9360 : (N : residue_intermediate_field w) ≠ 0 := by
    rw [← map_intCast (exists_residue_specialization w), Ne, residue_zero_iff_lt_one, not_lt]
    have : ((N : ring w) : F) = N := by push_cast; rfl
    rw [this, hN]
  obtain ⟨h_le_3612, h_arg_6481, h_arg_4050⟩ := hG (residue_intermediate_field w) h_loc_9360
  obtain ⟨L, _, _, filtration_height_data, yb, h_loc_24104⟩ := definable_exists_1 (residue_intermediate_field w) (G.map (Int.castRingHom _))
  have h_loc_6348 := exists_spanning_field_generators F K _ x y h_loc_7101 h_loc_21186 h_loc_23264 hH
  have h_loc_19844 := exists_spanning_field_generators (residue_intermediate_field w) L _ filtration_height_data yb h_le_3612 h_arg_6481 h_arg_4050 h_loc_24104
  let h_loc_4239 : (ring w)[X] := G.map (Int.castRingHom _)
  let i : ring w →+* K := (algebraMap F K).comp (ring w).subtype
  let j : ring w →+* L := (algebraMap (residue_intermediate_field w) L).comp (exists_residue_specialization w)
  have hy : y ^ 2 = eval₂ i x h_loc_4239 := by rw [hH.2.1, aeval_def, witt_transform_eq_symbol, witt_transform_eq_symbol]
  have hyb : yb ^ 2 = eval₂ j filtration_height_data h_loc_4239 := by rw [h_loc_24104.2.1, aeval_def, witt_transform_eq_symbol, witt_transform_eq_symbol]
  obtain ⟨φ, h_diff_31⟩ : ∃ φ, φ = lift h_loc_4239 i x y hy := ⟨_, rfl⟩
  obtain ⟨ψ, h_diff_43⟩ : ∃ ψ, ψ = lift h_loc_4239 j filtration_height_data yb hyb := ⟨_, rfl⟩
  have h_loc_22889 : ∀ P Q : (ring w)[X], φ (AdjoinRoot.mk _ (C P + C Q * X)) =
      aeval x (P.map (ring w).subtype) + aeval x (Q.map (ring w).subtype) * y := by
    intro P Q; rw [h_diff_31, lift_mk_linear, aeval_def, aeval_def, eval₂_map, eval₂_map]
  have h_loc_12941 : ∀ P Q : (ring w)[X], ψ (AdjoinRoot.mk _ (C P + C Q * X)) =
      aeval filtration_height_data (P.map (exists_residue_specialization w)) + aeval filtration_height_data (Q.map (exists_residue_specialization w)) * yb := by
    intro P Q; rw [h_diff_43, lift_mk_linear, aeval_def, aeval_def, eval₂_map, eval₂_map]
  have hφc : ∀ o : ring w, φ (AdjoinRoot.of _ (C o)) = algebraMap F K o := by
    intro o; rw [h_diff_31, exists_compatible_lift, eval₂_C]; rfl
  have h_loc_9247 : ∀ o : ring w, ψ (AdjoinRoot.of _ (C o)) = algebraMap (residue_intermediate_field w) L (exists_residue_specialization w o) := by
    intro o; rw [h_diff_43, exists_compatible_lift, eval₂_C]; rfl
  have h_loc_6306 : φ (AdjoinRoot.of _ X) = x := by rw [h_diff_31, exists_compatible_lift, eval₂_X]
  have h_loc_18362 : ψ (AdjoinRoot.of _ X) = filtration_height_data := by rw [h_diff_43, exists_compatible_lift, eval₂_X]
  have h_loc_3172 : φ (AdjoinRoot.root _) = y := by rw [h_diff_31, lift_root_eq]
  have h_loc_14386 : ψ (AdjoinRoot.root _) = yb := by rw [h_diff_43, lift_root_eq]
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨P, Q, rfl⟩ := differential_cover_transform h_loc_4239 r
    rw [h_loc_22889] at hr
    obtain ⟨hP, hQ⟩ := h_loc_6348.2.1 _ _ hr
    rw [Polynomial.map_eq_zero_iff Subtype.val_injective] at hP hQ
    simp [hP, hQ]
  have h_loc_12691 : ∀ P Q : (ring w)[X], P.map (exists_residue_specialization w) ≠ 0 ∨ Q.map (exists_residue_specialization w) ≠ 0 →
      ψ (AdjoinRoot.mk _ (C P + C Q * X)) ≠ 0 := by
    intro P Q h h0
    rw [h_loc_12941] at h0
    obtain ⟨h1, h2⟩ := h_loc_19844.2.1 _ _ h0
    tauto
  have eval_weighted_homogeneous_smul_1 : ∀ (p q : F[X]) (c : F) (P Q : (ring w)[X]), p = C c * P.map (ring w).subtype →
      q = C c * Q.map (ring w).subtype →
        aeval x p + aeval x q * y = algebraMap F K c * φ (AdjoinRoot.mk _ (C P + C Q * X)) := by
    intro p q c P Q hp hq
    rw [h_loc_22889, hp, hq]; simp only [map_mul, aeval_C]; ring
  have com_102 : ∀ f : K, f ∈ fg_adjoin_and_is_transcendence_basis φ ψ ∨ f⁻¹ ∈ fg_adjoin_and_is_transcendence_basis φ ψ := by
    intro f
    by_cases hf : f = 0
    · left; rw [hf]; exact zero_mem _
    obtain ⟨⟨p, q, s, hs, pairing_sub_left⟩, -⟩ := h_loc_6348.2.2 f
    have hxs : aeval x s ≠ 0 := fun h0 => hH.1 ⟨s, hs, h0⟩
    have hpq : p ≠ 0 ∨ q ≠ 0 := by
      by_contra! h0
      rw [h0.1, h0.2] at pairing_sub_left
      simp only [map_zero, zero_mul, add_zero, mul_eq_zero] at pairing_sub_left
      tauto
    obtain ⟨c₁, hc₁, S₁, S₂, hS₁, hS₂, h_loc_15499⟩ := exists_normalized_polynomial_family w s 0 (Or.inl hs)
    obtain ⟨c₂, hc₂, P, Q, hP, hQ, h_le_7967⟩ := exists_normalized_polynomial_family w p q hpq
    have e1 := eval_weighted_homogeneous_smul_1 s 0 c₁ S₁ S₂ hS₁ hS₂
    have e2 := eval_weighted_homogeneous_smul_1 p q c₂ P Q hP hQ
    simp only [map_zero, zero_mul, add_zero] at e1
    have h_ne_zero_904 : algebraMap F K c₁ ≠ 0 := (_root_.map_ne_zero _).2 hc₁
    have key : f * φ (AdjoinRoot.mk _ (C S₁ + C S₂ * X)) =
        algebraMap F K (c₂ / c₁) * φ (AdjoinRoot.mk _ (C P + C Q * X)) := by
      have h3 := pairing_sub_left
      rw [e1, e2] at h3
      rw [map_div₀, div_mul_eq_mul_div, eq_div_iff h_ne_zero_904]
      linear_combination h3
    by_cases hc : w (c₂ / c₁) ≤ 1
    · left
      refine ⟨AdjoinRoot.of _ (C ⟨_, (mem_of_valuation_tests w _).2 hc⟩) * AdjoinRoot.mk _ (C P + C Q * X),
        AdjoinRoot.mk _ (C S₁ + C S₂ * X), h_loc_12691 _ _ h_loc_15499, ?_⟩
      rw [map_mul, hφc, key]
    · right
      have hc' : w (c₂ / c₁)⁻¹ ≤ 1 := by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hc))
      refine ⟨AdjoinRoot.of _ (C ⟨_, (mem_of_valuation_tests w _).2 hc'⟩) * AdjoinRoot.mk _ (C S₁ + C S₂ * X),
        AdjoinRoot.mk _ (C P + C Q * X), h_loc_12691 _ _ h_le_7967, ?_⟩
      have h_le_8713 : algebraMap F K (c₂ / c₁) ≠ 0 := (_root_.map_ne_zero _).2 (div_ne_zero hc₂ hc₁)
      rw [map_mul, hφc]
      change _ = algebraMap F K (c₂ / c₁)⁻¹ * _
      rw [map_inv₀, eq_inv_mul_iff_mul_eq₀ h_le_8713, mul_left_comm, ← key, ← mul_assoc,
        inv_mul_cancel₀ hf, one_mul]
  have hmem : ∀ r, φ r ∈ comp_sub_1 com_102 := fun r => (mem_fraction_image_iff com_102).2 ⟨r, 1, by simp, by simp⟩
  have hconst : ∀ a : F, algebraMap F K a ∈ comp_sub_1 com_102 ↔ w a ≤ 1 := by
    intro a
    constructor
    · rintro ⟨c, b, hb, h⟩
      by_contra hlt
      rw [not_le] at hlt
      have ha : a ≠ 0 := by rintro rfl; rw [map_zero] at hlt; linarith
      have hlt' : w a⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hlt
      have hres : exists_residue_specialization w ⟨a⁻¹, (mem_of_valuation_tests w _).2 hlt'.le⟩ = 0 := (residue_zero_iff_lt_one w _).2 hlt'
      have hbc : b = AdjoinRoot.of _ (C ⟨a⁻¹, (mem_of_valuation_tests w _).2 hlt'.le⟩) * c := by
        apply hφ
        rw [map_mul, hφc, ← h]
        change _ = algebraMap F K a⁻¹ * _
        rw [map_inv₀, ← mul_assoc, inv_mul_cancel₀ ((_root_.map_ne_zero _).2 ha), one_mul]
      apply hb
      rw [hbc, map_mul, h_loc_9247, hres, map_zero, zero_mul]
    · intro ha
      have := hmem (AdjoinRoot.of _ (C ⟨a, (mem_of_valuation_tests w _).2 ha⟩))
      rwa [hφc] at this
  let ρ := lie_representation_of_adjoint_generation com_102 hφ
  have h_loc_5296 : ∀ r, ρ ⟨φ r, hmem r⟩ = ψ r := fun r => induced_map_apply_image com_102 hφ r (hmem r)
  have hsurj : Function.Surjective ρ := by
    let S : Subalgebra (residue_intermediate_field w) L :=
      { ρ.range.toSubsemiring with
        algebraMap_mem' := by
          intro c
          obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective c
          exact ⟨⟨_, hmem (AdjoinRoot.of _ (C o))⟩, by rw [h_loc_5296, h_loc_9247]⟩ }
    let E : IntermediateField (residue_intermediate_field w) L :=
      S.toIntermediateField (fun ℓ hℓ => matrix_reduction_mul_inv com_102 hφ ℓ hℓ)
    have hE : adjoin (residue_intermediate_field w) {filtration_height_data, yb} ≤ E := by
      rw [adjoin_le_iff]
      rintro ℓ (rfl | rfl)
      · exact ⟨⟨_, hmem (AdjoinRoot.of _ X)⟩, by rw [h_loc_5296, h_loc_18362]⟩
      · exact ⟨⟨_, hmem (AdjoinRoot.root _)⟩, by rw [h_loc_5296, h_loc_14386]⟩
    rw [h_loc_24104.2.2] at hE
    intro ℓ
    exact hE (IntermediateField.mem_top (x := ℓ))
  have hx : x ∈ comp_sub_1 com_102 := h_loc_6306 ▸ hmem _
  have h_loc_25062 : ρ ⟨x, hx⟩ = filtration_height_data := by
    have : (⟨x, hx⟩ : comp_sub_1 com_102) = ⟨φ (AdjoinRoot.of _ X), hmem _⟩ := Subtype.ext h_loc_6306.symm
    rw [this, h_loc_5296, h_loc_18362]
  have hy' : y ∈ comp_sub_1 com_102 := h_loc_3172 ▸ hmem _
  have h_mem_134 : ρ ⟨y, hy'⟩ = yb := by
    have : (⟨y, hy'⟩ : comp_sub_1 com_102) = ⟨φ (AdjoinRoot.root _), hmem _⟩ := Subtype.ext h_loc_3172.symm
    rw [this, h_loc_5296, h_loc_14386]
  refine ⟨comp_sub_1 com_102, residue_intermediate_field w, L, inferInstance, inferInstance, inferInstance, ρ, hx, hy',
    inferInstance, h_loc_9360, ⟨hconst, hsurj, ?_, ?_, ?_⟩, ?_⟩
  · ext ℓ
    constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have hwa : w a ≤ 1 := (hconst a).1 (ha ▸ f.2)
      have : f = ⟨φ (AdjoinRoot.of _ (C ⟨a, (mem_of_valuation_tests w _).2 hwa⟩)), hmem _⟩ :=
        Subtype.ext (ha.symm.trans (hφc ⟨a, (mem_of_valuation_tests w _).2 hwa⟩).symm :)
      rw [this, h_loc_5296, h_loc_9247]
      exact ⟨_, rfl⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective c
      refine ⟨⟨_, hmem (AdjoinRoot.of _ (C o))⟩, ⟨o.1, (hφc o).symm⟩, ?_⟩
      rw [h_loc_5296, h_loc_9247]
  · rw [h_loc_25062]
    rintro ⟨c, hc⟩
    exact h_loc_24104.1 (hc ▸ isAlgebraic_algebraMap c)
  · rw [h_loc_25062, h_loc_19844.1, h_loc_6348.1]
  · rw [h_loc_25062, h_mem_134]
    exact h_loc_24104

end dedekind_absolute_value

theorem dedekind_absolute_value : global_height_of_slope_comparison := by
  exact dedekind_absolute_value.prime_specialization_of_uniformizer

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
