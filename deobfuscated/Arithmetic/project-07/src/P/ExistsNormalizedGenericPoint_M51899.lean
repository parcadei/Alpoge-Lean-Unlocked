module
public import P.Value_M15303

@[expose] public section

noncomputable section
namespace Corollaries_1.PolynomialAdjoin
open NumberField Height Real Module MvPolynomial IsDedekindDomain w_arith.quadratic_field_conjugate_height_bound w_arith.IntegralWeierstrassModels_2 w_arith.V.EffectiveForm_1
  Corollaries_1.DifferentialMatrixModel Corollaries_1.IntegralWeierstrassModels

namespace exceptional_place_estimate

abbrev indexed_polynomial_space (k n : ℕ) : Type := (Fin (k + 2) × Fin (k + 2)) ⊕ Fin (k + 2) ⊕ Fin n

def exists_finite_coordinates_of_rel_prime (k n : ℕ) (a : Fin (k + 2)) : MvPolynomial (indexed_polynomial_space k n ⊕ Unit ⊕ Fin (k + 2)) ℤ :=
  X (.inr (.inr a)) - X (.inr (.inl ())) - X (.inl (.inr (.inl a)))

variable {L : Type} [Field L] {k n : ℕ}

def exists_nonzero_coeff_expansion (ρ : Fin (k + 1) → L) (z : Fin n → L) (x₀ : L) : indexed_polynomial_space k n → L :=
  Sum.elim (fun p => integral_family_over_fraction_field ρ p.1 - integral_family_over_fraction_field ρ p.2) (Sum.elim (fun a => x₀ - integral_family_over_fraction_field ρ a) z)

def exi_109 (ρ : Fin (k + 1) → L) (x₀ x : L) : Unit ⊕ Fin (k + 2) → L :=
  Sum.elim (fun _ => x - x₀) (fun a => x - integral_family_over_fraction_field ρ a)

def tangent_1 (L : Type) [Field L] (k : ℕ) : Unit → Unit ⊕ Fin (k + 2) → L := fun _ _ => 1

theorem valuation_point_coordinate_bound (y : Unit ⊕ Fin (k + 2) → L) (I : Unit → Unit ⊕ Fin (k + 2)) :
    coordinate_minor y (tangent_1 L k) I = (y (I ()))⁻¹ := by
  rw [coordinate_minor, Matrix.det_unique]
  simp [tangent_1]

theorem bounded_coprime_coordinates {g : ℕ} (hg : 4 ≤ g) (a : Fin (k + 2)) : Bounded_1 g (exists_finite_coordinates_of_rel_prime k n a) := by
  constructor
  · have h1 := totalDegree_sub (X (.inr (.inr a)) - X (.inr (.inl ())) : MvPolynomial (indexed_polynomial_space k n ⊕ Unit ⊕ Fin (k + 2)) ℤ)
      (X (.inl (.inr (.inl a))))
    have h2 := totalDegree_sub (X (.inr (.inr a)) : MvPolynomial (indexed_polynomial_space k n ⊕ Unit ⊕ Fin (k + 2)) ℤ) (X (.inr (.inl ())))
    simp only [totalDegree_X] at h1 h2
    unfold exists_finite_coordinates_of_rel_prime
    omega
  · have hs : (exists_finite_coordinates_of_rel_prime k n a).support ⊆ {Finsupp.single (.inr (.inr a)) 1, Finsupp.single (.inr (.inl ())) 1,
        Finsupp.single (.inl (.inr (.inl a))) 1} := by
      intro m hm
      have h := support_sub _ _ _ hm
      rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp (support_sub _ _ _ h) with h | h <;> simp_all [support_X]
      · simp_all [support_X]
    have hc : ∀ m, ((exists_finite_coordinates_of_rel_prime k n a).coeff m).natAbs ≤ 3 := by
      intro m
      simp only [exists_finite_coordinates_of_rel_prime, coeff_sub, coeff_X]
      split_ifs <;> simp
    calc ∑ m ∈ (exists_finite_coordinates_of_rel_prime k n a).support, ((exists_finite_coordinates_of_rel_prime k n a).coeff m).natAbs
        ≤ ∑ m ∈ ({Finsupp.single (.inr (.inr a)) 1, Finsupp.single (.inr (.inl ())) 1,
          Finsupp.single (.inl (.inr (.inl a))) 1} : Finset _), ((exists_finite_coordinates_of_rel_prime k n a).coeff m).natAbs :=
          Finset.sum_le_sum_of_subset hs
      _ ≤ 3 * 3 := by
          refine (Finset.sum_le_card_nsmul _ _ 3 fun m _ => hc m).trans ?_
          rw [smul_eq_mul]
          exact Nat.mul_le_mul_right 3 Finset.card_le_three
      _ ≤ 2 ^ g := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hg)

theorem presentation_relations_force_vanishing (ρ : Fin (k + 1) → L) (z : Fin n → L) (x₀ x : L) :
    polynomial_direction_condition_2 (exists_finite_coordinates_of_rel_prime k n) (exists_nonzero_coeff_expansion ρ z x₀) (exi_109 ρ x₀ x) (tangent_1 L k) := by
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · simp [exists_finite_coordinates_of_rel_prime, exists_nonzero_coeff_expansion, exi_109]
  · have : (Matrix.of fun i j => aeval (Sum.elim (exists_nonzero_coeff_expansion ρ z x₀) (exi_109 ρ x₀ x))
        (pderiv (.inr (.inr j)) (exists_finite_coordinates_of_rel_prime k n i))) = 1 := by
      ext i j
      simp [exists_finite_coordinates_of_rel_prime, pderiv_X, Pi.single_apply, Matrix.one_apply]
    rw [this, Matrix.det_one]
    exact one_ne_zero
  · simp [tangent_1]
  · simp [tangent_1, exists_finite_coordinates_of_rel_prime, pderiv_X, Pi.single_apply]


theorem univariate_degree_le_total_degree (H : MvPolynomial Unit L) : (uniqueAlgEquiv L Unit H).natDegree ≤ H.totalDegree := by
  conv_lhs => rw [H.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [uniqueAlgEquiv_monomial]
  exact (Polynomial.natDegree_monomial_le _).trans
    ((monomial_le_degreeOf () hd).trans (degreeOf_le_totalDegree H ()))

theorem normalized_image_condition (ρ : Fin (k + 1) → L) (x₀ : L) (X : Finset L) (N : ℕ) (hN : N < X.card) :
    point_set_condition N ((fun x => (exi_109 ρ x₀ x, tangent_1 L k)) '' (X : Set L)) := by
  classical
  intro H hH exists_weighted_homogeneous_monic_relation
  by_contra szp_100
  push Not at szp_100
  set P := uniqueAlgEquiv L Unit H with h_loc_20177
  have hP : P ≠ 0 := (map_ne_zero_iff _ (uniqueAlgEquiv L Unit).injective).mpr hH
  have scaled_root_bound : ∀ x ∈ X, P.IsRoot (x - x₀) := by
    intro x hx
    have h0 := szp_100 _ ⟨x, hx, rfl⟩
    have e := eval₂_const_uniqueAlgEquiv (f := H) (φ := RingHom.id L) (a := x - x₀)
    simp only [Polynomial.IsRoot, Polynomial.eval]
    rw [e]
    simpa [exi_109] using h0
  have hsub : X.image (· - x₀) ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (scaled_root_bound x hx))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (sub_left_injective)] at h1
  have h2 := (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
  have h3 : P.natDegree ≤ H.totalDegree := univariate_degree_le_total_degree H
  omega

theorem extended_coordinate_height_le {ρ : Fin (k + 1) → L} {J : ℝ} [NumberField L] (blo_104 : 0 ≤ J)
    (hρ : ∀ j, logHeight₁ (ρ j) ≤ J) (a : Fin (k + 2)) : logHeight₁ (integral_family_over_fraction_field ρ a) ≤ J := by
  refine Fin.cases ?_ (fun j => ?_) a
  · simpa [integral_family_over_fraction_field] using blo_104
  · simpa [integral_family_over_fraction_field] using hρ j

theorem log_height_sub_le_1 [NumberField L] {J : ℝ} (exists_weighted_homogeneous_monic_relation : finrank ℚ L ≤ n) (blo_104 : 1 ≤ J) {u v : L}
    (hu : logHeight₁ u ≤ J) (wed_100 : logHeight₁ v ≤ J) : logHeight₁ (u - v) ≤ (n + 2) * J := by
  have h := logHeight₁_sub_le u v
  rw [totalWeight_eq_finrank] at h
  have exh_100 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h2 : (finrank ℚ L : ℝ) * Real.log 2 ≤ n * J :=
    mul_le_mul (by exact_mod_cast exists_weighted_homogeneous_monic_relation) (exh_100.trans blo_104) (Real.log_nonneg (by norm_num)) (by positivity)
  nlinarith

theorem finite_place_eq_one_iff_order_zero [NumberField L] (w : FinitePlace L) {y : L} (hy : y ≠ 0) :
    w y = 1 ↔ finite_place_order (FinitePlace.maximalIdeal w) y = 0 := by
  have com_102 : (FinitePlace.maximalIdeal w).valuation L y ≠ 0 := by simpa using hy
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_eq_one,
    WithZeroMulInt.toNNReal_eq_one_iff _ _ (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _))]
  constructor
  · intro h
    simp only [finite_place_order, h, WithZero.log_one, neg_zero]
  · intro h
    have h' : WithZero.log ((FinitePlace.maximalIdeal w).valuation L y) = 0 := by simpa [finite_place_order] using h
    rw [← WithZero.exp_log com_102, h', WithZero.exp_zero]

theorem finite_place_sum_bound_2 [NumberField L] {A E : ℝ} {F : FinitePlace L → ℝ} {c : FinitePlace L → Prop}
    {dec : DecidablePred c} (h : A + ∑ᶠ w, (F w - if c w then w_arith.V.AffineRatioCover.log_residue_norm w else 0) ≤ E)
    (S : Set (HeightOneSpectrum (𝓞 L))) {U : Set (FinitePlace L)} (hU : U.Finite) (hF : ∀ w, F w ≠ 0 → w ∈ U)
    (hc : ∀ w, c w → w ∈ U ∧ FinitePlace.maximalIdeal w ∈ S)
    (hS : ∀ w, FinitePlace.maximalIdeal w ∈ S → w ∈ U) : A + ∑ᶠ w, F w ≤ prime_power_weight_bound S + E := by
  have hG : ∀ w, (if c w then w_arith.V.AffineRatioCover.log_residue_norm w else 0) ≠ 0 → w ∈ U := by
    intro w hw
    by_cases h_loc_8932 : c w
    · exact (hc w h_loc_8932).1
    · simp [h_loc_8932] at hw
  rw [finsum_sub_distrib (hU.subset hF) (hU.subset hG)] at h
  have hI : ∀ w : FinitePlace L, (if c w then w_arith.V.AffineRatioCover.log_residue_norm w else 0) ≤
      S.indicator log_residue_norm (FinitePlace.equivHeightOneSpectrum w) := by
    intro w
    by_cases h_loc_8932 : c w
    · simp only [h_loc_8932, ↓reduceIte, FinitePlace.equivHeightOneSpectrum_apply, Set.indicator_of_mem (hc w h_loc_8932).2]
      rfl
    · simp only [h_loc_8932, ↓reduceIte]
      exact Set.indicator_nonneg (fun v _ => Real.log_natCast_nonneg _) _
  have hle : ∑ᶠ w, (if c w then w_arith.V.AffineRatioCover.log_residue_norm w else 0) ≤ prime_power_weight_bound S := by
    calc _ ≤ ∑ᶠ w, S.indicator log_residue_norm (FinitePlace.equivHeightOneSpectrum w) :=
          finsum_le_finsum (hU.subset hG) (hU.subset fun w hw => hS w (Set.mem_of_indicator_ne_zero hw)) hI
      _ = ∑ᶠ v, S.indicator log_residue_norm v := finsum_comp_equiv _
      _ = prime_power_weight_bound S := (finsum_mem_def _ _).symm
  linarith

end exceptional_place_estimate

open exceptional_place_estimate in
theorem exceptional_place_estimate_of_degree_bound (exists_derivation_value_of_ne_zero : log_height_eq_sum_selected_place_logs) (G : ℕ → ℕ) (fibre : degree_bound_condition_1 G) : exceptional_place_estimate G := by
  intro k n g J θ L _ _ ρ z w₀ x₀ X analytic_bound_of_normalizer_reduction hL hg blo_104 hθ h_le_5931 hρ h_le_1549 h_loc_9044 h_arg_11347 hx₀ hX hcard
  classical
  have h_loc_19068 : Fintype.card (indexed_polynomial_space k n ⊕ Unit ⊕ Fin (k + 2)) ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith
  obtain ⟨p, hpT, hp⟩ := fibre g (indexed_polynomial_space k n) Unit (Fin (k + 2)) (exists_finite_coordinates_of_rel_prime k n) h_loc_19068
    (fun a => bounded_coprime_coordinates (by nlinarith) a) L (hL.1.trans (by nlinarith)) (exists_nonzero_coeff_expansion ρ z x₀)
    ((fun x => (exi_109 ρ x₀ x, tangent_1 L k)) '' (X : Set L)) (by rintro _ ⟨x, -, rfl⟩; exact presentation_relations_force_vanishing ρ z x₀ x)
    (normalized_image_condition ρ x₀ X _ hcard)
  obtain ⟨x, h_loc_23044, rfl⟩ := hpT
  refine ⟨x, h_loc_23044, ?_⟩
  obtain ⟨hxr, hxx₀, hxh, hcell⟩ := hX x h_loc_23044
  have eva_108 : ∀ a, x - integral_family_over_fraction_field ρ a ≠ 0 := fun a => Finset.prod_ne_zero_iff.mp hxr a (Finset.mem_univ a)
  have h_ne_188 : x - x₀ ≠ 0 := sub_ne_zero.mpr hxx₀
  obtain ⟨galois_integral_label, bL, hH⟩ := exists_derivation_value_of_ne_zero L (k + 1) (fun a => (x - integral_family_over_fraction_field ρ a)⁻¹) (fun a => inv_ne_zero (eva_108 a))
  let a' : InfinitePlace L → Unit → Unit ⊕ Fin (k + 2) :=
    fun w => if w = w₀ then fun _ => .inl () else fun _ => .inr (galois_integral_label w)
  let b' : FinitePlace L → Unit → Unit ⊕ Fin (k + 2) := fun w _ => .inr (bL w)
  have ha' : ∀ w, coordinate_minor (exi_109 ρ x₀ x) (tangent_1 L k) (a' w) ≠ 0 := by
    intro w
    rw [valuation_point_coordinate_bound]
    simp only [a']
    split_ifs <;> simp [exi_109, h_ne_188, eva_108]
  have hb' : ∀ w, coordinate_minor (exi_109 ρ x₀ x) (tangent_1 L k) (b' w) ≠ 0 := by
    intro w
    rw [valuation_point_coordinate_bound]
    simp [b', exi_109, eva_108]
  have key := hp a' b' ha' hb'
  simp only [valuation_point_coordinate_bound, b', exi_109, Sum.elim_inr] at key
  have hinf : ∑ w : InfinitePlace L, (w.mult : ℝ) * log (w (x - integral_family_over_fraction_field ρ (galois_integral_label w))⁻¹) - log θ ≤
      ∑ w : InfinitePlace L, (w.mult : ℝ) *
        log (w (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - integral_family_over_fraction_field ρ a) (a' w ()))⁻¹) := by
    have h_loc_5629 : ∀ w : InfinitePlace L, (w.mult : ℝ) * log (w (x - integral_family_over_fraction_field ρ (galois_integral_label w))⁻¹) +
        (if w = w₀ then -log θ else 0) ≤
        (w.mult : ℝ) * log (w (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - integral_family_over_fraction_field ρ a) (a' w ()))⁻¹) := by
      intro w
      by_cases hw : w = w₀
      · have hA : 0 < w (x - x₀) := w.pos_iff.mpr h_ne_188
        have hB : 0 < w (x - integral_family_over_fraction_field ρ (galois_integral_label w)) := w.pos_iff.mpr (eva_108 _)
        have hl : log (w (x - x₀)) ≤ log θ + log (w (x - integral_family_over_fraction_field ρ (galois_integral_label w))) := by
          rw [← Real.log_mul hθ.ne' hB.ne']
          exact Real.log_le_log hA (hw ▸ hcell _)
        have hm : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
        have hlt : log θ ≤ 0 := Real.log_nonpos hθ.le h_le_5931
        simp only [a', hw, ite_true, Sum.elim_inl, map_inv₀, Real.log_inv]
        rw [← hw]
        nlinarith
      · simp [a', hw]
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => h_loc_5629 w
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ w₀] at hsum
    simpa [sub_eq_add_neg] using hsum
  set U : Set (FinitePlace L) := ⋃ a, Function.mulSupport fun w : FinitePlace L => w (x - integral_family_over_fraction_field ρ a) with h_arg_1752
  have hU : U.Finite := Set.finite_iUnion fun a => FinitePlace.hasFiniteMulSupport (eva_108 a)
  have h_mem_1970 : ∀ w (a : Fin (k + 2)), w (x - integral_family_over_fraction_field ρ a) ≠ 1 → w ∈ U := fun w a h =>
    Set.mem_iUnion.mpr ⟨a, Function.mem_mulSupport.mpr h⟩
  have hfin := finite_place_sum_bound_2 key (exceptional_prime_set_1 ρ x \ (coordinate_prime_support ρ ∪ exceptional_prime_set_1 ρ x₀ ∪ tuple_prime_support z)) hU ?_ ?_ ?_
  rotate_left
  · intro w hw
    refine h_mem_1970 w (bL w) fun h1 => hw ?_
    rw [map_inv₀, h1, inv_one, Real.log_one]
  · rintro w ⟨h_loc_16179, -, hs⟩
    refine ⟨h_mem_1970 w _ hs, ⟨bL w, fun h0 => hs ((finite_place_eq_one_iff_order_zero w (eva_108 _)).mpr h0)⟩, ?_⟩
    simp only [Set.mem_union, not_or]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨a, b, hab, h_loc_11950⟩
      have hnz : integral_family_over_fraction_field ρ a - integral_family_over_fraction_field ρ b ≠ 0 := sub_ne_zero.mpr (hρ.2.ne hab)
      exact h_loc_11950 ((finite_place_eq_one_iff_order_zero w hnz).mp (h_loc_16179 (.inl (a, b)) hnz))
    · rintro ⟨a, h_loc_11950⟩
      have hnz : x₀ - integral_family_over_fraction_field ρ a ≠ 0 := Finset.prod_ne_zero_iff.mp hx₀ a (Finset.mem_univ a)
      exact h_loc_11950 ((finite_place_eq_one_iff_order_zero w hnz).mp (h_loc_16179 (.inr (.inl a)) hnz))
    · rintro ⟨j, h_loc_11950⟩
      by_cases hz : z j = 0
      · exact h_loc_11950 (by simp [hz, finite_place_order])
      · exact h_loc_11950 ((finite_place_eq_one_iff_order_zero w hz).mp (h_loc_16179 (.inr (.inr j)) hz))
  · rintro w ⟨⟨a, h_loc_11950⟩, -⟩
    exact h_mem_1970 w a fun h1 => h_loc_11950 ((finite_place_eq_one_iff_order_zero w (eva_108 a)).mp h1)
  have hr := extended_coordinate_height_le (by linarith) h_le_1549
  have hcf : ∀ j, logHeight₁ (exists_nonzero_coeff_expansion ρ z x₀ j) ≤ (n + 2) * J := by
    rintro (⟨a, b⟩ | a | j)
    · exact log_height_sub_le_1 hL.1 blo_104 (hr a) (hr b)
    · exact log_height_sub_le_1 hL.1 blo_104 h_arg_11347 (hr a)
    · have := h_loc_9044 j
      simp only [exists_nonzero_coeff_expansion, Sum.elim_inr]
      nlinarith
  have hq : ∀ l, logHeight₁ (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - integral_family_over_fraction_field ρ a) l) ≤ (n + 2) * J := by
    rintro (_ | a)
    · exact log_height_sub_le_1 hL.1 blo_104 hxh h_arg_11347
    · exact log_height_sub_le_1 hL.1 blo_104 hxh (hr a)
  have hs1 := Finset.sum_le_card_nsmul Finset.univ _ _ fun j (_ : j ∈ Finset.univ) => hcf j
  have det_eq_weight_two_minor := Finset.sum_le_card_nsmul Finset.univ _ _ fun l (_ : l ∈ Finset.univ) => hq l
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
    nsmul_eq_mul] at hs1 det_eq_weight_two_minor
  push_cast at hs1 det_eq_weight_two_minor
  have h_loc_15947 : (k : ℝ) ≤ n := by exact_mod_cast analytic_bound_of_normalizer_reduction
  have h_loc_20465 : ((k + 2) * (k + 2) + (k + 2 + n) + (1 + (k + 2)) : ℝ) ≤ (n + 4) ^ 2 := by nlinarith
  have h_mem_733 : (0 : ℝ) ≤ (n + 2) * J := by positivity
  set S1 := ∑ j, logHeight₁ (exists_nonzero_coeff_expansion ρ z x₀ j) with hS1
  set paired_coordinate_locus_1 := ∑ l, logHeight₁ (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - integral_family_over_fraction_field ρ a) l) with hS2
  have hsum : S1 + paired_coordinate_locus_1 ≤ (n + 4) ^ 2 * ((n + 2) * J) := by
    have := mul_le_mul_of_nonneg_right h_loc_20465 h_mem_733
    nlinarith
  have hA : S1 + paired_coordinate_locus_1 + log |(discr L : ℝ)| ≤ (n + 4) ^ 3 * J := by
    have h2 : (1 : ℝ) ≤ 2 * (n + 4) ^ 2 := by nlinarith
    nlinarith [hL.2]
  have hg0 : (0 : ℝ) < g := by
    have : 0 < g := lt_of_lt_of_le (by positivity) hg
    exact_mod_cast this
  have hE : 1 / ((g : ℝ) + 1) * (S1 + paired_coordinate_locus_1) + log |(discr L : ℝ)| / ((g : ℝ) + 1) ≤ (n + 4) ^ 3 * J / g := by
    have e1 : 1 / ((g : ℝ) + 1) * (S1 + paired_coordinate_locus_1) + log |(discr L : ℝ)| / ((g : ℝ) + 1) =
        (S1 + paired_coordinate_locus_1 + log |(discr L : ℝ)|) / ((g : ℝ) + 1) := by ring
    have hN : (0 : ℝ) ≤ (n + 4) ^ 3 * J := mul_nonneg (by positivity) (by linarith)
    rw [e1]
    calc (S1 + paired_coordinate_locus_1 + log |(discr L : ℝ)|) / ((g : ℝ) + 1) ≤ (n + 4) ^ 3 * J / ((g : ℝ) + 1) := by gcongr
      _ ≤ (n + 4) ^ 3 * J / g := div_le_div_of_nonneg_left hN hg0 (by linarith)
  have hc : tuple_local_size ρ x = logHeight fun a => (x - integral_family_over_fraction_field ρ a)⁻¹ := rfl
  rw [hc, hH]
  linarith
end Corollaries_1.PolynomialAdjoin
