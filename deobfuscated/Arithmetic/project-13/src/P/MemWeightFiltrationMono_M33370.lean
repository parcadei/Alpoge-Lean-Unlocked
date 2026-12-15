import P.PrimeFieldPolynomialLaw_M09190

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 NumberField translated_modular_norm

namespace local_coordinates_polynomial_valuation_bound

variable {F : Type} [Field F] [NumberField F]

theorem two_le_number_field_constant : 2 ≤ twice_degree_sq_mul_exp_log_discriminant F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hr : 0 ≤ log_discriminant F :=
    div_nonneg (Real.log_nonneg hD) (by positivity)
  have he : 1 ≤ Real.exp (log_discriminant F) := Real.one_le_exp hr
  unfold twice_degree_sq_mul_exp_log_discriminant
  nlinarith [one_le_pow₀ (n := 2) hd]

theorem log_residue_norm_nonneg (x : 𝓞 F) : 0 ≤ log_residue_norm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)

theorem integer_norm_ne_zero {x : 𝓞 F} (hx : x ≠ 0) : Algebra.norm ℤ x ≠ 0 := by
  intro h
  have h' : Algebra.norm ℚ (x : F) = 0 := by
    rw [← Algebra.coe_norm_int, h, Int.cast_zero]
  exact hx (by simpa using (Algebra.norm_eq_zero_iff (R := ℚ)).mp h')

theorem norm_factor_sum_over_places {x : 𝓞 F} (hx : x ≠ 0) :
    derivation_finset_prod (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  unfold derivation_finset_prod
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs (integer_norm_ne_zero hx)

theorem log_residue_norm_mul {a b : 𝓞 F} (ha : a ≠ 0) (hb : b ≠ 0) :
    log_residue_norm (a * b) = log_residue_norm a + log_residue_norm b := by
  unfold log_residue_norm
  rw [norm_factor_sum_over_places (mul_ne_zero ha hb), norm_factor_sum_over_places ha, norm_factor_sum_over_places hb, ← add_div, map_mul,
      Int.cast_mul,
    abs_mul, Real.log_mul]
  · exact abs_ne_zero.mpr (by exact_mod_cast integer_norm_ne_zero ha)
  · exact abs_ne_zero.mpr (by exact_mod_cast integer_norm_ne_zero hb)

theorem abs_norm_le_house_pow (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

theorem log_residue_norm_le (x : 𝓞 F) : log_residue_norm x ≤ lie_hom_of_commutator x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold log_residue_norm derivation_finset_prod lie_hom_of_commutator
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((abs_norm_le_house_pow x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem infinite_place_apply_le_house_1 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem house_le_of_forall_norm_le {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem generator_bound_of_house_le {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : lie_hom_of_commutator x ≤
    Real.log B :=
  Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem log_mul_exp {c : ℝ} (hc : 0 < c) (t : ℝ) : Real.log (c * Real.exp t) = Real.log c + t := by
  rw [Real.log_mul hc.ne' (Real.exp_pos t).ne', Real.log_exp]

end local_coordinates_polynomial_valuation_bound

open local_coordinates_polynomial_valuation_bound in
theorem logarithmic_bound_of_exp_and_log (h₁ : number_field_polynomial_condition_20) (h₂ : arithmetic_polynomial_condition_9) : homogeneous_base_change_condition := by
  intro F _ _ u hu
  obtain ⟨v, wed_100, hU⟩ := h₁ F u hu
  obtain ⟨V, hV, hM⟩ := h₁ F v wed_100
  have hμ : 2 ≤ twice_degree_sq_mul_exp_log_discriminant F := two_le_number_field_constant
  have hcu : 1 ≤ Real.exp (log_residue_norm u) := Real.one_le_exp (log_residue_norm_nonneg u)
  have h_le_1258 : 1 ≤ Real.exp (log_residue_norm v) := Real.one_le_exp (log_residue_norm_nonneg v)
  obtain ⟨h_mem_1589, h_le_3004, h_le_1262, h_loc_10400⟩ := h₂ F (u * v) _ (by nlinarith) hU
  obtain ⟨-, h_loc_13404, -, h_le_4603⟩ := h₂ F (v * V) _ (by nlinarith) hM
  have hμ0 : 0 < twice_degree_sq_mul_exp_log_discriminant F := by linarith
  have h_le_6051 : log_residue_norm v ≤ Real.log (3 * twice_degree_sq_mul_exp_log_discriminant F) := by
    have := h_loc_10400
    rw [log_residue_norm_mul hu wed_100, log_mul_exp (by positivity)] at this
    linarith
  have h_le_7497 : Real.exp (log_residue_norm v) ≤ 3 * twice_degree_sq_mul_exp_log_discriminant F := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * twice_degree_sq_mul_exp_log_discriminant F)]
    exact Real.exp_le_exp.mpr h_le_6051
  have h_le_6932 : 3 * twice_degree_sq_mul_exp_log_discriminant F * Real.exp (log_residue_norm v) ≤ 9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2 := by nlinarith
  have exh_100 : Real.log (3 * twice_degree_sq_mul_exp_log_discriminant F) ≤ Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F) :=
    Real.log_le_log (by positivity) (by linarith)
  refine ⟨u * v, V, v * V, by ring, mul_ne_zero wed_100 hV, h_mem_1589, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [log_mul_exp hμ0] at h_le_1262
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ twice_degree_sq_mul_exp_log_discriminant F)
    linarith
  ·
    have h := generator_bound_of_house_le (by nlinarith) h_le_3004
    rw [log_mul_exp (by positivity)] at h
    linarith [log_residue_norm_le u]
  ·
    set m := max 1 (house (u : F)) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have h_loc_5380 : ∀ w : InfinitePlace F, w (V : F) ≤ 9 * twice_degree_sq_mul_exp_log_discriminant F * m := by
      intro w
      have h_loc_20672 := (hU w).1
      have h_loc_21970 := (hM w).2
      have hwu : w (u : F) ≤ m := (infinite_place_apply_le_house_1 w _).trans (le_max_right _ _)
      have hwv : 0 ≤ w (v : F) := AbsoluteValue.nonneg _ _
      have hwV : 0 ≤ w (V : F) := AbsoluteValue.nonneg _ _
      push_cast at h_loc_20672 h_loc_21970
      rw [map_mul] at h_loc_20672 h_loc_21970
      have h1 : twice_degree_sq_mul_exp_log_discriminant F ≤ m * w (v : F) := by nlinarith [mul_le_mul_of_nonneg_right hwu hwv]
      have h2 : twice_degree_sq_mul_exp_log_discriminant F * w (V : F) ≤ twice_degree_sq_mul_exp_log_discriminant F * (9 * twice_degree_sq_mul_exp_log_discriminant F * m) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hwV]
      exact le_of_mul_le_mul_left h2 hμ0
    have h := generator_bound_of_house_le (by nlinarith) (house_le_of_forall_norm_le h_loc_5380)
    rw [Real.log_mul (by positivity) (by positivity)] at h
    exact h.trans_eq (add_comm _ _)
  · exact generator_bound_of_house_le (by nlinarith) (h_loc_13404.trans h_le_6932)
  · exact h_le_4603.trans (Real.log_le_log (by positivity) h_le_6932)

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

private lemma weight_rename_of_proportional (p : ℕ) {ι ι' : Type} (n : ℕ) (f : ι → ι') (ω : ι → ℝ)
    (ω' : ι' → ℝ) (c : ℝ)
    (hω : ∀ l, ω' (f l) = c * ω l) (e : RelationTerm (fun _ : ι => n) → RelationTerm (fun _ : ι' => n))
    (he : ∀ v, (e v).1 = (f v.1.1, v.1.2)) (a : Mat_100 fun _ : ι => n) :
    finrank_adjoin_le_card_of_galois_labels p ω' (a.mapDomain e) = c * finrank_adjoin_le_card_of_galois_labels p ω a := by
  unfold finrank_adjoin_le_card_of_galois_labels
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_smul]), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun v _ => ?_
  simp only [exists_monic_division_degree_bound, he, hω, nsmul_eq_mul]
  ring

private lemma exists_support_preimage_of_rename_1 {σ τ K : Type} [CommRing K] (e : σ → τ) (G : MvPolynomial σ K)
    {d : τ →₀ ℕ} (hd : d ∈ (rename e G).support) : ∃ a ∈ G.support, a.mapDomain e = d := by
  obtain ⟨a, ha, hG⟩ := coeff_rename_ne_zero e G d (mem_support_iff.1 hd)
  exact ⟨a, mem_support_iff.2 hG, ha⟩

theorem polynomial_dependence_condition_holds : polynomial_dependence_condition := by
  intro p _ K _ ι ι' n f ω ω' c γ hc hω
  constructor
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := exists_support_preimage_of_rename_1 _ G hd
    have h : finrank_adjoin_le_card_of_galois_labels p ω a ≤ γ := (mem_restrictSupport_iff K).1 hG ha
    refine (weight_rename_of_proportional p n f ω ω' c hω _ ?_ a).trans_le (mul_le_mul_of_nonneg_left h hc)
    exact fun _ => rfl
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := exists_support_preimage_of_rename_1 _ G hd
    have h : γ ≤ finrank_adjoin_le_card_of_galois_labels p ω a := (mem_restrictSupport_iff K).1 hG ha
    refine (mul_le_mul_of_nonneg_left h hc).trans_eq (weight_rename_of_proportional p n f ω ω' c hω _ ?_ a).symm
    exact fun _ => rfl

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace CoefficientEstimates

theorem witt_support_constant_coeff_map (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ)
    (f : ι → ι')
    (l : ι) :
    rename_polynomial_variables K n f ((exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0) =
        (exists_universal_support_polynomial p (fun _ : ι' => n) K (f l)).coeff 0 := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs with h
  · exact rename_X _ _
  · exact map_zero _

end CoefficientEstimates

theorem prime_field_condition_holds : polynomial_system_degree_condition := by
  intro p _ K _ ι ι' n f l
  rw [disjoint_average_norm_dist_bounds, disjoint_average_norm_dist_bounds, aeval_X, aeval_X, map_pow, CoefficientEstimates.witt_support_constant_coeff_map]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

end

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace PolynomialPlaceBounds

theorem map_universal_witt_polynomial_1 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (l : ι) :
    WittVector.map (rename_polynomial_variables K n f).toRingHom (exists_universal_support_polynomial p (fun _ : ι => n) K l) =
        exists_universal_support_polynomial p (fun _ : ι' => n) K (f l) := by
  refine WittVector.ext fun j => ?_
  simp only [WittVector.map_coeff, exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs with h
  · simp only [rename_polynomial_variables, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X _ _
  · simp

theorem witt_hom_map_const (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (a : WittVector p K) :
    WittVector.map (rename_polynomial_variables K n f).toRingHom (WittVector.map (C : K →+* Pol_101 K fun _ : ι => n) a) =
      WittVector.map (C : K →+* Pol_101 K fun _ : ι' => n) a := by
  refine WittVector.ext fun j => ?_
  simp [WittVector.map_coeff, rename_polynomial_variables]

end PolynomialPlaceBounds

theorem polynomial_coefficient_condition_holds_4 : polynomial_system_coefficient_condition := by
  intro p _ ι ι' n f P
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, eval₂_C, PolynomialPlaceBounds.witt_hom_map_const]
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P l hP => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hP, PolynomialPlaceBounds.map_universal_witt_polynomial_1]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace mv_polynomial_system_condition_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι ι' κ κ' : Type} {n : ℕ}

theorem map_coordinate_eval {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (ψ : S →ₐ[K] S')
    (r : WittCoordinateLift p κ S) (G : Pol_101 K fun _ : κ => n) :
    ψ (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ => n)
        (fun i => WittVector.map ψ.toRingHom (r i)) G := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

theorem witt_coordinate_rename_compatibility (h₂ : ev_rename_polynomial_variables) (f : ι → ι') (e : κ → κ') (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n))
    (r' : WittCoordinateLift p κ' (Pol_101 K fun _ : ι' => n))
    (hr : ∀ i, r' (e i) = WittVector.map (rename_polynomial_variables K n f).toRingHom (r i))
    (G : Pol_101 K fun _ : κ => n) :
    rename_polynomial_variables K n f (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ' => n) r' (rename_polynomial_variables K n e G) := by
  rw [h₂ p K (Pol_101 K fun _ : ι' => n) κ κ' n e r' G, map_coordinate_eval]
  have twisted_real_part_cosine_bound : (fun i => r' (e i)) = fun i => WittVector.map (rename_polynomial_variables K n f).toRingHom (r i) := funext hr
  rw [twisted_real_part_cosine_bound]

end mv_polynomial_system_condition_2

open mv_polynomial_system_condition_2 in
theorem polynomial_system_of_prime_field_conditions (h₁ : polynomial_dependence_condition) (h₂ : ev_rename_polynomial_variables) : mv_polynomial_system_condition_2 := by
  intro p _ K _ ι ι' κ κ' n k k' f e r r' hk hr
  rintro _ ⟨x, ⟨G, hG, rfl⟩, rfl⟩
  obtain ⟨h_loc_10555, h_loc_16413⟩ := hG
  refine ⟨rename_polynomial_variables K n e G, ⟨?_, ?_⟩, (witt_coordinate_rename_compatibility h₂ f e r r' hr G).symm⟩
  · have h := (h₁ p K κ κ' n e 1 1 1 1 zero_le_one fun _ => (one_mul _).symm).2 ⟨G, h_loc_10555, rfl⟩
    rwa [one_mul] at h
  · have h := (h₁ p K κ κ' n e 1 1 1 k zero_le_one fun _ => (one_mul _).symm).1 ⟨G, h_loc_16413, rfl⟩
    rw [one_mul] at h
    have hmono : weight_filtration_1 p (fun _ : κ' => n) K 1 (k : ℝ) ≤ weight_filtration_1 p (fun _ : κ' => n) K 1 (k' : ℝ) := by
      unfold weight_filtration_1
      exact restrictSupport_mono K fun a (ha : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ (k : ℝ)) =>
          ha.trans (by exact_mod_cast hk)
    exact hmono h

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace polynomial_ideal_product_bound

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem local_degree_scaling {v : RelationTerm dep} {k : ℕ} {a : Mat_100 dep} (ha : a ∈ ((X v ^ k : Pol_101 K dep)).support) :
    finrank_adjoin_le_card_of_galois_labels p 1 a = k * exists_monic_division_degree_bound p v := by
  classical
  rw [X_pow_eq_monomial] at ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem mem_weight_filtration_mono_2 {γ γ' : ℝ} (h : γ ≤ γ') {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K 1 γ) :
    Q ∈ weight_filtration_1 p dep K 1 γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

def constant_arity_term {n : ℕ} (hn : 0 < n) (l : ι) : RelationTerm fun _ : ι => n := ⟨(l, 0), hn⟩

theorem local_degree_normalization {n : ℕ} (hn : 0 < n) (l : ι) :
    ((p ^ (n - 1) : ℕ) : ℝ) * exists_monic_division_degree_bound p (constant_arity_term hn l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  simp only [exists_monic_division_degree_bound, constant_arity_term, Nat.cast_pow, hpn, zero_add, pow_one]
  field_simp

theorem support_index_recovery {n : ℕ} (hn : 0 < n) (l : ι) (t : ℕ) {a : Mat_100 fun _ : ι => n}
    (ha : a ∈ ((X (constant_arity_term hn l) ^ (p ^ (n - 1) * t) : Pol_101 K fun _ : ι => n)).support) :
        finrank_adjoin_le_card_of_galois_labels p 1 a = t := by
  rw [local_degree_scaling ha, Nat.cast_mul, mul_comm ((p ^ (n - 1) : ℕ) : ℝ), mul_assoc, local_degree_normalization, mul_one]

theorem universal_coordinate_mem_weight_filtration {n : ℕ} (hn : 0 < n) (l : ι) :
    (X (constant_arity_term hn l) ^ p ^ (n - 1) : Pol_101 K fun _ : ι => n) ∈ weight_filtration_1 p (fun _ : ι => n) K 1 1 := by
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [← mul_one (p ^ (n - 1))] at ha
  rw [support_index_recovery hn l 1 ha, Nat.cast_one]
end degrees

variable {p : ℕ} [Fact p.Prime] {ν κ : Type} {n : ℕ}

theorem transform_variable (hn : 0 < n) (l : ν) :
    disjoint_average_norm_dist_bounds p (fun _ : ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X l) = X (constant_arity_term hn l) ^ p ^ (n - 1) := by
  simp [disjoint_average_norm_dist_bounds, exists_universal_support_polynomial, constant_arity_term, hn]

theorem eval_witt_coordinate_minor (hn : 0 < n) (m : witt_vector_ring p) (a b c : ν) :
    (eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p))
        (C m * X a - X b * X c)).coeff 0 =
      C (m.coeff 0) * X (constant_arity_term hn a) - X (constant_arity_term hn b) * X (constant_arity_term hn c) := by
  change WittVector.constantCoeff _ = _
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, map_sub, map_mul]
  simp [WittVector.map_coeff, exists_universal_support_polynomial, constant_arity_term, hn]

theorem nat_cast_mul_mem_weight_filtration {γ : ℝ} (N : ℕ) {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ν => n}
    (hQ : Q ∈ weight_filtration_1 p (fun _ : ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ) :
    (N : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ν => n) * Q ∈ weight_filtration_1 p (fun _ : ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ := by
  rw [← nsmul_eq_mul]
  exact nsmul_mem hQ N

theorem associated_submodule_change_index (hn : 0 < n) (r : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ν => n)) (i : κ)
    {t k' : ℕ}
    (ht : 1 ≤ t) (exists_spanning_coordinates : t ≤ k') : ((r i).coeff 0 ^ p ^ (n - 1)) ^ t ∈ associated_submodule_2 p
        (PrimeLocalAnalysis.padic_matrix_set_transform p) n k' r := by
  rw [← pow_mul, associated_submodule_2]
  refine ⟨X (constant_arity_term hn i) ^ (p ^ (n - 1) * t),
      ⟨mem_filtration_iff_support.2 fun a ha => ?_, mem_iff_support_weight_le.2 fun a ha => ?_⟩, ?_⟩
  · rw [support_index_recovery hn i t ha]; exact_mod_cast ht
  · rw [support_index_recovery hn i t ha]; exact_mod_cast exists_spanning_coordinates
  · change ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) r (X (constant_arity_term hn i) ^ _) = _
    rw [map_pow, ev, aeval_X]
    rfl

end polynomial_ideal_product_bound

open polynomial_ideal_product_bound in
theorem polynomial_ideal_product_estimate : polynomial_ideal_product_bound := by
  intro p _ ν κ n k k' g r i m a b c hn hm hgk hk hr
  rw [transform_variable hn a, transform_variable hn b]
  have hR : (r i).coeff 0 = C (m.coeff 0) * X (constant_arity_term hn a) - X (constant_arity_term hn b) * X
      (constant_arity_term hn c) := by
    rw [hr, eval_witt_coordinate_minor hn]
  have hm0 : m.coeff 0 ≠ 0 := (hm.map WittVector.constantCoeff).ne_zero
  have hc0 : m.coeff 0 ^ p ^ (n - 1) ≠ 0 := pow_ne_zero _ hm0
  have h_loc_15541 : (r i).coeff 0 ^ p ^ (n - 1) =
      C (m.coeff 0 ^ p ^ (n - 1)) * X (constant_arity_term hn a) ^ p ^ (n - 1) -
      X (constant_arity_term hn b) ^ p ^ (n - 1) * X (constant_arity_term hn c) ^ p ^ (n - 1) := by
    rw [hR, sub_pow_char_pow, mul_pow, mul_pow, map_pow]
  have hA : X (constant_arity_term hn a) ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1))⁻¹ *
      ((r i).coeff 0 ^ p ^ (n - 1) + X (constant_arity_term hn b) ^ p ^ (n - 1) * X
          (constant_arity_term hn c) ^ p ^ (n - 1)) := by
    rw [h_loc_15541, sub_add_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ s ?_
  rw [hA, mul_pow, ← map_pow, mul_assoc, ← smul_eq_C_mul, add_pow, Finset.sum_mul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t ht => ?_)
  have polynomial_growth_of_matrix_bounds : t ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  have hb := universal_coordinate_mem_weight_filtration (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) hn b
  have hc := universal_coordinate_mem_weight_filtration (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) hn c
  rcases Nat.eq_zero_or_pos t with rfl | exc_101
  · rw [pow_zero, one_mul, Nat.sub_zero, mul_pow, show ∀ u v w z :
        Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
    refine mem_weight_filtration_mono_2 ?_ (mul_mem_weight_filtration_add_2 (nat_cast_mul_mem_weight_filtration _ (pow_mem_weight_filtration_4 hc g)) hy)
    have : g + k ≤ k' := by omega
    have : ((g + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast at this
    linarith
  · rw [show ∀ u v w z : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right
        (associated_submodule_change_index hn r i exc_101 (k' := k') (by omega))) ?_
    refine mem_weight_filtration_mono_2 ?_ (mul_mem_weight_filtration_add_2 (nat_cast_mul_mem_weight_filtration _ (pow_mem_weight_filtration_4 (mul_mem_weight_filtration_add_2 hb hc) (g - t))) hy)
    have : (g - t) * 2 + k ≤ k' := by omega
    have : (((g - t) * 2 + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast [Nat.cast_sub polynomial_growth_of_matrix_bounds] at this ⊢
    linarith
end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

end
