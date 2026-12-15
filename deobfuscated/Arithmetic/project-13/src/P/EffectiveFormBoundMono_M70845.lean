import P.Tower_M45656
import P.RadicalMapMaximalIdealOfReducedFibers_M83655

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial NumberField Module Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error w_arith.RelativeForm_1
open w_arith.One (lead local_section_absolute_value_condition absolute_value_condition_11 degree_cutoff)
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open AbcStatement_1 (ht)
open Fintype (card)

namespace absolute_value_condition_of_polynomial_bounds

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {Q : MvPolynomial σ ℤ} (h : Bounded_1 g Q) (hg : g ≤ g') :
    Bounded_1 g' Q :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem polynomial_size_bounds_mono_1 {σ : Type} {r : ℕ} {𝓛 : PointedFieldExtension σ r} {g g' : ℕ} (h : 𝓛.Pol_100 g) (hg : g ≤ g') :
    𝓛.Pol_100 g' :=
  ⟨h.1.trans hg, fun i => effective_form_bound_mono (h.2.1 i) hg, fun i => effective_form_bound_mono (h.2.2 i) hg⟩

theorem polynomial_size_bounds_mono {γ ι ζ φ μ κ : Type} {𝒜 : Int_103 γ ι ζ φ μ κ} {g g' : ℕ} (h : 𝒜.Pol_100 g)
    (hg : g ≤ g') :
    𝒜.Pol_100 g' :=
  ⟨effective_form_bound_mono h.1 hg, fun j f i => effective_form_bound_mono (h.2.1 j f i) hg, fun j f =>
      effective_form_bound_mono (h.2.2.1 j f) hg,
    fun i => effective_form_bound_mono (h.2.2.2 i) hg⟩

variable {s r : ℕ} {φ R : Type} [CommRing R] {P : SplitIndexSystem s r φ} {z : WeightedLevelRepresentation s r φ R}

theorem rank_level_bounds_mono {W T θ g g' : ℕ} (h : P.RankLevelSizeBounds W T θ g) (hg : g ≤ g') : P.RankLevelSizeBounds W T θ g' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun j =>
      ⟨(h.2.2.2.2.1 j).1.trans hg, fun k => ((h.2.2.2.2.1 j).2 k).trans hg⟩,
    h.2.2.2.2.2⟩

theorem scale_separation_bounds_mono {q q' : R → Prop} (hq : ∀ a, q a → q' a) (h : P.ScaleSeparationBounds z q) : P.ScaleSeparationBounds z q' :=
  ⟨fun l => hq _ (h.1 l), fun a => ⟨hq _ (h.2.1 a).1, hq _ (h.2.1 a).2⟩,
    fun j => ⟨hq _ (h.2.2 j).1, fun f i => hq _ ((h.2.2 j).2 f i)⟩⟩

omit [CommRing R] in
theorem abs_predicate_mono {q q' : R → Prop} (hq : ∀ a, q a → q' a) (h : P.absolute_value_predicate_condition z q) :
    P.absolute_value_predicate_condition z q' :=
  ⟨fun l => ⟨hq _ (h.1 l).1, fun k => hq _ ((h.1 l).2 k)⟩, fun a =>
      ⟨hq _ (h.2.1 a).1, hq _ (h.2.1 a).2⟩,
    fun j f i => hq _ (h.2.2 j f i)⟩

theorem beta_ne_zero {F : Type} [Field F] {P : SplitIndexSystem s r φ} {z : WeightedLevelRepresentation s r φ F} {D W T e t : ℕ}
    (hz : P.AuxiliarySizeBounds z D W T e t) (hu : P.ScaleSeparationBounds z (· ≠ 0)) (j : Option (Fin (s + 1))) (f : φ) :
        z.β j f ≠ 0 := by
  rcases j with _ | j
  · rw [(hz.2 f).2.1]; exact pow_ne_zero _ (hu.1 _)
  · intro h0
    have hj := ((hz.2 f).2.2 j).2.2.2
    rw [h0, zero_mul, zero_mul] at hj
    refine (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hu.1 l))
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (hu.2.2 j).2 f i))) hj.symm

theorem card_polynomial_variable_le {s r K : ℕ} (hK : s + r ≤ K) : card (PolynomialVariable s r) + 1 ≤ 5 * (K + 1) ^ 2 := by
  simp only [PolynomialVariable, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
  nlinarith

theorem auxiliary_length_bound {K s r l D W len h_loc_7631 period_growth_bounds block_matrix_complexity_bound Y : ℕ} (hK : s + r ≤ K)
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1))
    (hlen : len ≤ 10 * (2 ^ l + 1) * ((s + r + 1) * (D + 2)) ^ 3)
    (h_le_7038 : h_loc_7631 ≤ (period_growth_bounds + 1) * (s + r + 2) ^ 3)
    (h_loc_9882 : period_growth_bounds ≤ (W + 2) ^ (4 * K)) (h_loc_1323 : block_matrix_complexity_bound + 1 ≤ 5 * (K + 1) ^ 2) :
    2 ^ l + 1 + len + h_loc_7631 + r * (s + 1) + (s + 1 + 1) * (period_growth_bounds + 1) * (block_matrix_complexity_bound + 1) ≤ Y := by
  have c1 : len ≤ 10 * (2 ^ l + 1) * ((K + 1) * (D + 2)) ^ 3 := hlen.trans (by gcongr)
  have c2 : h_loc_7631 ≤ ((W + 2) ^ (4 * K) + 1) * (K + 2) ^ 3 := h_le_7038.trans (by gcongr)
  have curve_point_vanishing_of_fiber_hypotheses : r * (s + 1) ≤ K * (K + 1) := by gcongr <;> omega
  have integer_ring_criterion_of_saturation : (s + 1 + 1) * (period_growth_bounds + 1) * (block_matrix_complexity_bound + 1) ≤
      (K + 2) * ((W + 2) ^ (4 * K) + 1) * (5 * (K + 1) ^ 2) := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) h_loc_1323
  have hX : 2 ^ l + 1 ≤ (2 ^ l + 1) * ((K + 1) * (D + 2)) ^ 3 :=
    Nat.le_mul_of_pos_right _ (pow_pos (by positivity) _)
  rw [hY]
  linarith

theorem total_degree_subst_le_2 {π ι R : Type} [CommRing R] (c : π → R) (P : MvPolynomial (π ⊕ ι) ℤ) :
    (subst c P).totalDegree ≤ P.totalDegree := by
  unfold subst
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show (algebraMap ℤ (MvPolynomial ι R)) (P.coeff a) =
      C ((P.coeff a : R)) by simp, totalDegree_C, zero_add]
  unfold Finsupp.prod
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree ha)
  unfold Finsupp.sum
  refine Finset.sum_le_sum fun v _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  rcases v with v | v
  · simp [totalDegree_C]
  · have hX : (X v : MvPolynomial ι R).totalDegree ≤ 1 := by
      rcases subsingleton_or_nontrivial R with h | h
      · simp [Subsingleton.elim (X v : MvPolynomial ι R) 0]
      · simp [totalDegree_X]
    simpa using Nat.mul_le_mul_left (a (Sum.inr v)) hX

theorem map_subst_1 {π ι R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (c : π → R)
    (P : MvPolynomial (π ⊕ ι) ℤ) : (subst c P).map f = subst (fun g => f (c g)) P := by
  unfold subst
  have : (MvPolynomial.map f).comp (aeval (R := ℤ)
      (Sum.elim (fun k => C (c k)) (X : ι → MvPolynomial ι R))).toRingHom
      = (aeval (R := ℤ) (Sum.elim (fun k => C (f (c k)))
          (X : ι → MvPolynomial ι R'))).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun v => ?_
    · simp
    · rcases v with v | v <;> simp
  exact congrArg (fun φ : MvPolynomial (π ⊕ ι) ℤ →+* MvPolynomial ι R' => φ P) this

theorem map_complement_jacobian {σ ν R R' : Type} [Fintype ν] [DecidableEq ν] [CommRing R] [CommRing R']
    (f : R →+* R')
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) : (complement_jacobian ρ).map f = complement_jacobian fun i => (ρ i).map f := by
  unfold complement_jacobian
  rw [show (MvPolynomial.map f) _ = (MvPolynomial.map f : MvPolynomial (σ ⊕ ν) R →+* _) _ from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [pderiv_map]

section Span
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

theorem bounded_adjoin_representation_mono (hL : SeparatingFormFamily.polynomial_elimination_condition_70) {c c' : ℕ} {a : WittVector p S}
    (h : bounded_adjoin_representation p K n w c a)
    (hc : c ≤ c') : bounded_adjoin_representation p K n w c' a := fun j hj => by
  have hle : (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤
      (c' : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by
    gcongr
  exact (hL p K n η S w).1 hle (h j hj)

private theorem bounded_adjoin_int_cast_1 (hL : SeparatingFormFamily.polynomial_elimination_condition_70) (c : ℕ) (m : ℤ) :
    bounded_adjoin_representation p K n w c (m : WittVector p S) :=
  bounded_adjoin_representation_mono hL (c := 0) (by simpa using (hL p K n η S w).2.2.2.2.1 m) (Nat.zero_le c)

private theorem witt_scalar_mem_zero_weight (hL : SeparatingFormFamily.polynomial_elimination_condition_70) (a : WittVector p K) :
    bounded_adjoin_representation p K n w ((0 : ℕ) : ℝ) (WittVector.map (algebraMap K S) a) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one]
  refine Submodule.smul_mem _ _ ?_
  simpa using (hL p K n η S w).2.1

private theorem bounded_adjoin_representation_mul (hL : SeparatingFormFamily.polynomial_elimination_condition_70) {c c' : ℕ} {a b : WittVector p S}
    (ha : bounded_adjoin_representation p K n w c a)
    (hb : bounded_adjoin_representation p K n w c' b) : bounded_adjoin_representation p K n w (c + c' : ℕ) (a * b) :=
  (hL p K n η S w).2.2.2.2.2.2.1 c c' a b ha hb

private theorem bounded_adjoin_sum (hL : SeparatingFormFamily.polynomial_elimination_condition_70) {c : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → WittVector p S)
    (h : ∀ i ∈ s, bounded_adjoin_representation p K n w c (f i)) : bounded_adjoin_representation p K n w c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (bounded_adjoin_representation p K n w c)
      (fun _ _ ha hb => ((hL p K n η S w).2.2.2.2.2.1 c _ _ ha hb).1)
    (by simpa using bounded_adjoin_int_cast_1 hL (w := w) c 0) h

private theorem bounded_adjoin_representation_pow (hL : SeparatingFormFamily.polynomial_elimination_condition_70) {c : ℕ} {a : WittVector p S}
    (ha : bounded_adjoin_representation p K n w c a) (m : ℕ) :
    bounded_adjoin_representation p K n w (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using bounded_adjoin_int_cast_1 hL (w := w) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact bounded_adjoin_representation_mul hL ih ha

private theorem bounded_adjoin_prod (hL : SeparatingFormFamily.polynomial_elimination_condition_70) {ι : Type} [DecidableEq ι] (s : Finset ι)
    (c : ι → ℕ)
    (f : ι → WittVector p S) (h : ∀ i ∈ s, bounded_adjoin_representation p K n w (c i) (f i)) :
    bounded_adjoin_representation p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using bounded_adjoin_int_cast_1 hL (w := w) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact bounded_adjoin_representation_mul hL (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Span

theorem witt_polynomial_evaluation_bound_1 (hL : SeparatingFormFamily.polynomial_elimination_condition_70) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    {S : Type}
    [CommRing S] [Algebra K S] (n : ℕ) {γ ι : Type} (c : γ → WittVector p K)
        (x : ι → WittVector p S)
    (E : WittVector p S) (A : MvPolynomial (γ ⊕ ι) ℤ) :
    bounded_adjoin_representation p K n (fun o : Option ι => o.elim E x) ((A.totalDegree + 1 : ℕ) : ℝ)
      (E * eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap K S) (c g)) x A) := by
  classical
  set w : Option ι → WittVector p S := fun o => o.elim E x
  have h_loc_8305 : ∀ v : γ ⊕ ι, bounded_adjoin_representation p K n w ((1 : ℕ) : ℝ)
      (Sum.elim (fun g => WittVector.map (algebraMap K S) (c g)) x v) := by
    rintro (g | l)
    · exact bounded_adjoin_representation_mono hL (witt_scalar_mem_zero_weight hL (c g)) zero_le_one
    · exact_mod_cast (hL p K n (Option ι) S w).2.2.2.1 (some l)
  have hA : bounded_adjoin_representation p K n w (A.totalDegree : ℝ)
      (eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap K S) (c g)) x A) := by
    unfold eval_nested_mv_polynomial
    rw [coe_eval₂Hom, eval₂_eq]
    refine bounded_adjoin_sum hL _ _ fun d hd => ?_
    refine bounded_adjoin_representation_mono hL (c := 0 + ∑ i ∈ d.support, d i * 1)
      (bounded_adjoin_representation_mul hL (bounded_adjoin_int_cast_1 hL _ _)
          (bounded_adjoin_prod hL _ _ _ fun i _ => bounded_adjoin_representation_pow hL (h_loc_8305 i) _)) ?_
    simpa [Finsupp.sum] using le_totalDegree hd
  rw [add_comm]
  exact bounded_adjoin_representation_mul hL (by exact_mod_cast (hL p K n (Option ι) S w).2.2.2.1 none) hA

theorem witt_polynomial_condition_mono {p : ℕ} [Fact p.Prime] {m : ℕ} {K σ ν : Type} [Field K] [Fintype ν]
    [DecidableEq ν]
    {ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)} {θ k k' : ℕ} {Q : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)}
    (h : witt_polynomial_coordinate_condition_1 p m ρ θ k Q) (hk : k ≤ k') : witt_polynomial_coordinate_condition_1 p m ρ θ k' Q := by
  obtain ⟨E, hE, hQ⟩ := h
  have hd : ∀ {ι : Type} (dep : ι → ℕ), weight_filtration_1 p dep K 1 (k : ℝ) ≤ weight_filtration_1 p dep K 1 (k' : ℝ) := fun dep =>
    restrictSupport_mono K (Set.ofPred_subset_ofPred.2 fun _ ha => le_trans ha (Nat.cast_le.2 hk))
  refine ⟨E, hE.trans hk, mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ (hd _))) (hd _) hQ⟩

end absolute_value_condition_of_polynomial_bounds

open absolute_value_condition_of_polynomial_bounds absolute_value_condition_of_polynomial_bounds.RankLevelSizeBounds in
theorem number_field_abs_condition_holds : absolute_value_condition_of_polynomial_bounds := by
  intro special_linear h_arg_7129 h_arg_14177 h_arg_8497 h_loc_1522 h_loc_4938 h_arg_3728 h_loc_17609 F _ _ K k L s r 𝓛 c x V A J hk h_le_3510 hs hr hK
      h_loc_7044 h_loc_14065 blo_104 h_loc_19600
  by_contra hno
  obtain ⟨shi_101, hyA⟩ : ∃ n, n = 2 * L + 40 * (K + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ n, n = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * shi_101 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ n, n = l + 10 * K + 10 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n, n = K * 2 ^ l * (l + 10 * K + 10) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ n, n = l + K * (10 * K + 15 + shi_101) + 1 := ⟨_, rfl⟩
  obtain ⟨pri_110, h_loc_22316⟩ : ∃ n, n = K * (K * (10 * K + 15 + shi_101) + shi_101 + 5) + 3 := ⟨_, rfl⟩
  obtain ⟨hK1, uniform_points_of_field_descent, h_loc_10976, h_loc_15266, hKW, hθ, h_mem_1604, hB, h_arg_11805⟩ :=
      deg_101 hk h_le_3510 hs hr hK hyA hl hD hW hT h_loc_22316
  obtain ⟨stable_under_block_det, h_loc_5630⟩ : ∃ n, n = W + 2 ^ 2 ^ L := ⟨_, rfl⟩
  obtain ⟨ConvexEquivariantParametrization, h_measurable_43⟩ : ∃ n, n = hom_congruence_of_trace_nondegenerate (2 ^ l + 2) 2 (D + 1) := ⟨_, rfl⟩
  obtain ⟨G2, differential_eq⟩ : ∃ n, n = hom_congruence_of_trace_nondegenerate 0 2 stable_under_block_det := ⟨_, rfl⟩
  have hle_108 : ConvexEquivariantParametrization ≤ (2 ^ l + 2 + (D + 1) + 2) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) :=
      h_measurable_43 ▸ (h_arg_7129 _).2.1 _ _
  have hle_102 : G2 ≤ (0 + (W + 2 ^ 2 ^ L) + 2) ^ (0 + 11) ^ (2 * 9 ^ 2) :=
      differential_eq ▸ h_loc_5630 ▸ (h_arg_7129 _).2.1 _ _
  obtain ⟨coordinate_variable, h_le_6348⟩ : ∃ n, n = s + r + D + W + T + ConvexEquivariantParametrization + G2 + (W + 2) ^ (4 * K) + 2 ^ 2 ^ L :=
      ⟨_, rfl⟩
  obtain ⟨scaled_degree_difference_correction, h_loc_20745⟩ : ∃ n, n = (coordinate_variable + 2) ^ 20 + 10 * (K + 1) * (2 ^ 2 ^ L + 1) * W + 2 ^ l + 2 ^ l :=
      ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ n, n = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1) :=
          ⟨_, rfl⟩
  obtain ⟨pol_113, constantH_1⟩ : ∃ n, n = (scaled_degree_difference_correction + 2) ^ 100 + Y := ⟨_, rfl⟩
  obtain ⟨hTop, h_le_1457⟩ := tower_1 hk h_le_3510 hs hr hK hyA hl hD hW hle_108 hle_102 (hT ▸ h_le_6348) h_loc_20745 hY constantH_1
  have hXC : coordinate_variable + 2 ≤ scaled_degree_difference_correction := by
    have := Nat.le_self_pow (by norm_num : (20 : ℕ) ≠ 0) (coordinate_variable + 2); rw [h_loc_20745]; omega
  have hCF : scaled_degree_difference_correction + 2 ≤ pol_113 := by
    have := Nat.le_self_pow (by norm_num : (100 : ℕ) ≠ 0) (scaled_degree_difference_correction + 2); rw [constantH_1]; omega
  have h_le_6933 : pol_113 + 2 ≤ 2 ^ 2 ^ hei_104 K k L s :=
    (Nat.le_self_pow (pow_ne_zero _ (by norm_num)) _).trans hTop
  have h_le_311 : G2 ≤ coordinate_variable := by rw [h_le_6348]; omega
  have h_le_7995 : 2 ^ 2 ^ L ≤ coordinate_variable := by rw [h_le_6348]; omega
  have h_loc_7989 : ∀ y : F, 0 ≤ ht y := fun y =>
      div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_le_2133 : 0 ≤ height_1 c := add_nonneg zero_le_one (Finset.sum_nonneg fun g _ => h_loc_7989 _)
  have hfe : 1 ≤ logarithmic_field_height F := (special_linear F).1 ▸ ((special_linear F).2 1).1
  have h_le_2172 : logarithmic_field_height F ≤ number_field_bound (2 ^ hei_104 K k L s) F :=
    (special_linear F).1 ▸ ((special_linear F).2 1).2.2 _ Nat.one_le_two_pow
  have h_loc_16021 : 0 ≤ J := le_trans (by have := ((special_linear F).2 (2 ^ hei_104 K k L s)).1; positivity) blo_104

  have h_lt_1342 : 0 < 2 ^ 2 ^ L := by positivity
  have h_lt_64 : 0 < 2 ^ l := by positivity
  have h_loc_2778 : ((hom_congruence_of_trace_nondegenerate 0 2 stable_under_block_det : ℕ) : ℝ) * (height_1 c + logarithmic_field_height F) ≤ J := by
    refine le_trans ?_ blo_104
    rw [← differential_eq]
    have : (G2 : ℝ) ≤ ((2 ^ 2 ^ hei_104 K k L s : ℕ) : ℝ) := by exact_mod_cast (by omega : G2 ≤ _)
    gcongr
  obtain ⟨e, he, h_arg_695⟩ := h_loc_1522 (2 ^ l) D
  obtain ⟨φ, hφ, P, h_arg_13810, h_loc_20711, h_loc_24622⟩ :=
      h_arg_3728 F K k s r D W T (r * (l - shi_101 - 4)) pri_110 stable_under_block_det 𝓛 c x V A J hk hs hK h_loc_10976
    h_loc_15266 hKW hθ h_mem_1604 (h_loc_5630 ▸ Nat.le_add_right _ _)
            (polynomial_size_bounds_mono_1 h_loc_7044 (h_loc_5630 ▸ Nat.le_add_left _ _)) h_loc_14065 h_loc_2778 h_loc_19600 hno
  rw [← differential_eq] at h_loc_20711
  obtain ⟨z₀, a₀, b₀, hzx, h_loc_8030, h_le_4107, h_arg_11937, hrel, hinf, hfin, horder⟩ := h_loc_24622 e
  replace he : e ≤ ConvexEquivariantParametrization := by rw [h_measurable_43]; exact he
  obtain ⟨ι, hι, 𝒜, h_le_1564, h𝒜, h_loc_9540, h_loc_3732⟩ := h_loc_4938 s r D W T (r * (l - shi_101 - 4)) e G2 coordinate_variable φ P 𝓛
    (rank_level_bounds_mono h_loc_20711 h_le_311) (polynomial_size_bounds_mono_1 h_loc_7044 h_le_7995) (by rw [h_le_6348]; omega)
  obtain ⟨len, hlen, pro_100, extended_function_family, h_arg_10942⟩ := h_arg_695 s r W T (r * (l - shi_101 - 4)) (2 ^ l) G2 scaled_degree_difference_correction φ P
    (rank_level_bounds_mono h_loc_20711 (by omega)) h_loc_10976 hB (by
      beta_reduce; rw [← h_measurable_43]; have := Nat.le_self_pow (by norm_num : (20 : ℕ) ≠ 0) (coordinate_variable + 2); omega)

  have h_loc_22701 : ∀ {R : Type} [CommRing R] (c' : 𝓛.γ → R) (i : Fin r),
      (subst c' (𝓛.ρ i)).totalDegree ≤ 2 ^ 2 ^ L :=
    fun c' i => (total_degree_subst_le_2 c' _).trans (h_loc_7044.2.2 i).1
  have hCA : ∀ (p : ℕ) [Fact p.Prime], pol_113 < p → ∀ c', 𝒜.witt_generator_condition p (2 ^ l + 1) pol_113 len pro_100 c' := by
    intro p _ hp c' S _ _ row_state_condition E
    dsimp only
    intro hE
    have h_lt_457 : scaled_degree_difference_correction < p := by omega
    obtain ⟨z, h_arg_8985, h_arg_4462, h_arg_7151, h_arg_7615, h_loc_10657, h_loc_24495⟩ :=
      h_loc_9540 (WittVector p S) (fun g => WittVector.map (algebraMap (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) S)
          (c' g)) row_state_condition E hE
    obtain ⟨Q, hQa, h_loc_18077, h_loc_7783⟩ := h_arg_8497 p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (Fin s) (Fin r)
        (fun i => subst c' (𝓛.ρ i)) K (2 ^ L)
      l shi_101 (2 ^ l) (by simpa using hr) (by simpa using hK) (fun i => h_loc_22701 c' i)
          (by omega) le_rfl uniform_points_of_field_descent h_arg_11805
    rw [Fintype.card_fin, ← hW] at hQa h_loc_18077
    rw [← hD] at hQa
    have h_loc_10579 : T - 1 = l + K * (10 * K + 15 + shi_101) := by omega
    have hq : ∀ a, (∃ A : MvPolynomial (𝓛.γ ⊕ ι) ℤ, A.totalDegree ≤ (coordinate_variable + 2) ^ 20 ∧
        a = E * eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c' g)) row_state_condition A) →
        bounded_adjoin_representation p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (2 ^ l + 1) (fun o : Option ι => o.elim E row_state_condition) (scaled_degree_difference_correction : ℝ) a := by
      rintro a ⟨A', hA', rfl⟩
      exact bounded_adjoin_representation_mono h_arg_14177 (witt_polynomial_evaluation_bound_1 h_arg_14177 p _ _ c' row_state_condition E A') (by omega)
    have h_loc_21485 : witt_vector_mv_polynomial_eval p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) z.x (complement_jacobian fun i => subst c' (𝓛.ρ i)) =
        eval z.x (complement_jacobian fun i => subst
            (fun g => WittVector.map (algebraMap (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c' g))
          (𝓛.ρ i)) := by
      simp only [witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_eq_eval_map, map_complement_jacobian, map_subst_1]
    have hc := h_arg_10942 p h_lt_457 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) S (Option ι) (fun i => subst c' (𝓛.ρ i)) Q z
      (fun o : Option ι => o.elim E row_state_condition) (fun i => (h_loc_22701 c' i).trans (by omega)) hQa
      (witt_polynomial_condition_mono h_loc_18077 (by omega)) (by rw [h_loc_10579]; exact h_loc_7783) h_arg_8985
      (scale_separation_bounds_mono (fun a ⟨h1, a', h2, h3⟩ => ⟨hq a h1, a', h2, hq a' h3⟩) h_arg_4462)
      (by obtain ⟨h1, a', h2, h3⟩ := h_arg_7151; rw [h_loc_21485]; exact ⟨hq _ h1, a', h2, hq _ h3⟩)
      (abs_predicate_mono hq h_arg_7615) pol_113 (by omega)
    have e1 : witt_constraint_polynomials (fun i => (subst c' (𝓛.ρ i)).map
        (WittVector.map (algebraMap (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) S))) z =
        fun i => eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c' g)) row_state_condition
            (𝒜.ρ i) := by
      funext i; simp only [map_subst_1]; exact h_loc_24495 i
    have h_le_1699 := fun j f => (h_loc_10657 j f).1
    have h_loc_2926 : ∀ j f, P.eval2_pderiv_sum_smul_map z j f = fun i =>
        E * eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c' g)) row_state_condition
            (𝒜.z j f i) :=
      fun j f => funext (h_loc_10657 j f).2
    rw [e1] at hc
    simp only [h_le_1699, h_loc_2926] at hc
    simpa only [add_tsub_cancel_right] using hc

  rw [← differential_eq] at h_loc_8030 h_arg_11937
  obtain ⟨t, even_theta_relations_of_arithmetic_data, hD0, h_loc_847, h_loc_15463⟩ := h_loc_3732 F c z₀ (fun a => ht a ≤ (G2 : ℝ) * J) h_loc_8030 h_le_4107
    (by rw [hzx]; simpa [MvPolynomial.coe_aeval_eq_eval] using h_loc_14065.jacobian_ne_zero) h_arg_11937
  have h_loc_20677 : 2 ^ l + 1 + len + card ι + card (Fin r × Option (Fin s)) +
      card (Option (Fin (s + 1))) * (card φ + 1) * (card (PolynomialVariable s r) + 1) ≤ Y := by
    have := auxiliary_length_bound hK hY hlen h_le_1564 h_arg_13810 (card_polynomial_variable_le (s := s) (r := r) hK)
    simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin] using this
  have h_loc_23403 : (G2 : ℝ) ≤ pol_113 := by exact_mod_cast (by omega : G2 ≤ pol_113)
  refine h_loc_17609 𝓛.γ ι (PolynomialVariable s r) φ (Option (Fin (s + 1))) (Fin r × Option (Fin s)) 𝒜
      (2 ^ l + 1) len Y pol_113 pro_100
    (Nat.succ_pos _) h_loc_20677 (by omega) (by have := h_loc_7044.1; omega)
        (polynomial_size_bounds_mono h𝒜 (by omega)) hCA F J c t
    (fun _ => a₀) (fun _ => b₀) ?_ (fun i =>
        (even_theta_relations_of_arithmetic_data i).trans (mul_le_mul_of_nonneg_right h_loc_23403 h_loc_16021)) hD0 ?_
    (fun i => (h_loc_15463 i).trans (hrel i)) ?_ ?_ ?_
  · have h1 : ((pol_113 : ℝ) + 2) ^ ((Y + 2) ^ 10 ^ 20) ≤ ((2 ^ 2 ^ hei_104 K k L s : ℕ) : ℝ) := by
      exact_mod_cast hTop
    have h2 := ((special_linear F).2 _).2.2 _ h_le_1457
    refine le_trans ?_ blo_104
    have h3 : 0 ≤ height_1 c + number_field_bound ((Y + 2) ^ 10 ^ 20) F :=
        add_nonneg h_le_2133 (by linarith [((special_linear F).2 ((Y + 2) ^ 10 ^ 20)).1])
    exact (mul_le_mul_of_nonneg_right h1 h3).trans (by gcongr)
  · intro j f h
    have := (h_loc_847 j f).1
    rw [h, zero_div] at this
    exact beta_ne_zero h_loc_8030 h_le_4107 j f this.symm
  · intro j w i; rw [(h_loc_847 j _).2 i]; exact hinf j w i
  · intro j w i; rw [(h_loc_847 j _).2 i]; exact hfin j w i
  · intro i _
    have h_loc_24996 : (fun f => eval_nested_mv_polynomial c t (𝒜.β (pro_100 i) f) / eval_nested_mv_polynomial c t 𝒜.D) = z₀.β (pro_100 i) :=
        funext fun f => (h_loc_847 _ f).1
    rw [h_loc_24996]
    exact horder (pro_100 i) fun j' h => extended_function_family i j' h

end w_arith.FixedDegree_1

end

namespace w_arith.FixedDegree_1
open w_arith.V.CoprimeSumHypotheses

private lemma lt_double_exponential (m : ℕ) : m < 2 ^ 2 ^ m :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)

private lemma add_two_le_four_mul_pow (g d b X : ℕ) (hg : g ≤ (d + b + 2) ^ X) (hb : d + 2 ≤ b)
    (hX : 1 ≤ X) : g + 2 ≤ (4 * b) ^ X := by
  have h1 : (d + b + 2) ^ X ≤ (2 * b) ^ X := Nat.pow_le_pow_left (by omega) X
  have h2 : 2 ≤ (2 * b) ^ X :=
    calc 2 ≤ (2 * b) ^ 1 := by rw [pow_one]; omega
      _ ≤ (2 * b) ^ X := Nat.pow_le_pow_right (by omega) hX
  have h3 : 2 ≤ 2 ^ X :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) hX
  have h4 : (4 * b) ^ X = 2 ^ X * (2 * b) ^ X := by rw [← mul_pow]; ring_nf
  rw [h4]
  nlinarith

private lemma uni_113 (m d k : ℕ) (hm : 1 ≤ m) :
    (2 ^ m + 2) * ((d + 11) ^ k * (d + 3)) ≤ 2 ^ (m + (k + 2) * (d + 11)) := by
  have e1 : 2 ^ m + 2 ≤ 2 ^ (m + 1) := by
    have : 2 ≤ 2 ^ m :=
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    rw [pow_succ]; omega
  have e2 : (d + 11) ^ k ≤ 2 ^ (k * (d + 11)) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans_eq (pow_mul' 2 k (d + 11)).symm
  have spe_100 : d + 3 ≤ 2 ^ (d + 11) :=
    le_trans (by omega) (Nat.lt_two_pow_self (n := d + 11)).le
  calc (2 ^ m + 2) * ((d + 11) ^ k * (d + 3))
      ≤ 2 ^ (m + 1) * (2 ^ (k * (d + 11)) * 2 ^ (d + 11)) :=
        Nat.mul_le_mul e1 (Nat.mul_le_mul e2 spe_100)
    _ = 2 ^ (m + 1 + k * (d + 11) + (d + 11)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ 2 ^ (m + (k + 2) * (d + 11)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private lemma log_height_upper_bound (hF : siegel_generator_iteration_bounds) (d L : ℕ) :
    log_height_bound_2 d L ≤ (d + 2 ^ 2 ^ (L + 8 * (d + 3)) + 2) ^ ((d + 11) ^ 1458) := by
  have h := (hF d).2.1 (9 ^ 3) (2 ^ 2 ^ (L + 8 * (d + 3)))
  rw [show 2 * 9 ^ 3 = 1458 by norm_num] at h
  exact h

theorem logarithmic_growth_condition_holds_1 : logarithmic_growth_condition_2 := by
  intro hF d L
  have hB : d + 2 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) :=
    le_trans (by omega) (lt_double_exponential (L + 8 * (d + 3))).le
  have hX : ∀ k, 1 ≤ (d + 11) ^ k := fun k => Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1 := add_two_le_four_mul_pow _ _ _ _ (log_height_upper_bound hF d L) hB (hX 1458)
  have h4 : 4 * 2 ^ 2 ^ (L + 8 * (d + 3)) = 2 ^ (2 ^ (L + 8 * (d + 3)) + 2) := by
    rw [pow_add]; ring
  have weight_difference_bound : L + 8 * (d + 3) + (1458 + 2) * (d + 11) = L + log_height_bound_1 d := by
    simp only [log_height_bound_1]; omega
  calc (log_height_bound_2 d L + 2) ^ (d + 3)
      ≤ ((4 * 2 ^ 2 ^ (L + 8 * (d + 3))) ^ ((d + 11) ^ 1458)) ^ (d + 3) :=
        Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((2 ^ (L + 8 * (d + 3)) + 2) * ((d + 11) ^ 1458 * (d + 3))) := by
        rw [h4, ← pow_mul, ← pow_mul]
    _ ≤ 2 ^ 2 ^ (L + 8 * (d + 3) + (1458 + 2) * (d + 11)) :=
        Nat.pow_le_pow_right (by norm_num) (uni_113 _ d 1458 (by omega))
    _ = 2 ^ 2 ^ (L + log_height_bound_1 d) := by rw [weight_difference_bound]

end w_arith.FixedDegree_1

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.AllDegreesForm_1.height_bound_with_error w_arith.RelativeForm_1
open AbcStatement_1 (ht)

namespace fixed_degree_log_reduction

private theorem ht_nonneg_of_number_field {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem lie_word_height_nonneg {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ height_1 c := by
  unfold height_1
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg_of_number_field (c j)]

private theorem height_recurrence_le (g d : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    h + ((g : ℝ) + 1) ^ d * (g * h) ≤ (((g + 1) ^ (d + 1) : ℕ) : ℝ) * h := by
  have h1 : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ d :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  push_cast
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right h1 hh]

private theorem double_exp_le_log_height (h_loc_9611 : recursive_degree_number_field_log_condition) (d L : ℕ) : 2 ^ 2 ^ L ≤ log_height_bound_2 d L :=
  (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))).trans
    (h_loc_9611 d _)

end fixed_degree_log_reduction

open fixed_degree_log_reduction in
theorem fixed_degree_log_reduction_1 : fixed_degree_log_reduction := by
  intro _ hnext h_loc_3218 h_loc_9611 h_le_4076 hmono k F _ _ _ _ _ d n L s x₀ 𝓛 c hd h0 h1 hs hsize h_arg_9844 hL
      h_loc_16384 h_le_2507
  have hrel : bounded_field_coordinates (log_height_bound_2 d L) (log_height_bound_2 d L * height_1 c)
      (projective_coefficient_polynomial k d x₀ ∘ 𝓛.e) :=
    h_loc_3218 k F d n L x₀ 𝓛 c hd h0 h1 hsize h_arg_9844 (by omega) hL h_loc_16384 h_le_2507
  obtain ⟨h_loc_4366, c', hsz', hst', hs', h_loc_19600⟩ :=
    hnext k d _ 𝓛 c _ _ (hmono _ _ 𝓛 _ _ (double_exp_le_log_height h_loc_9611 d L) hsize) h_arg_9844 hrel
  refine ⟨h_loc_4366, c', by omega, hmono _ _ h_loc_4366 _ _ (h_le_4076 d L) hsz', hst', ?_⟩
  exact h_loc_19600.trans (height_recurrence_le _ d (lie_word_height_nonneg c))

end w_arith.FixedDegree_1

end
