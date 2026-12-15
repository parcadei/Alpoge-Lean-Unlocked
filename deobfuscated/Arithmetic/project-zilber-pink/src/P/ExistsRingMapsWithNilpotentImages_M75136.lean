import P.ExistsSymplecticActionWithShift_M97442
import P.EvalAndPolyNeZeroOfValuationOne_M15888
import P.ExistsChartForParameterFiber_M37141

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_index_list_1
open Polynomial finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations finite_scale_index.IntegralValuations.P finite_scale_index.ValuationLinearAlgebra
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext

section
variable {L : Type} [Field L] {O : ValuationSubring L}
theorem admissible_polynomial_family_estimate (P Q : L[X]) (hP : ∀ i, P.coeff i ∈ O) (hQ : ∀ i, Q.coeff i ∈ O) (h : ∀ i, O.valuation ((P * Q).coeff i) < 1) :
    (∀ i, O.valuation (P.coeff i) < 1) ∨ ∀ i, O.valuation (Q.coeff i) < 1 := by
  obtain ⟨P, rfl⟩ := (mem_lifts (f := O.subtype) P).1 ((lifts_iff_coeff_lifts P).2 fun i => ⟨⟨_, hP i⟩, rfl⟩)
  obtain ⟨Q, rfl⟩ := (mem_lifts (f := O.subtype) Q).1 ((lifts_iff_coeff_lifts Q).2 fun i => ⟨⟨_, hQ i⟩, rfl⟩)
  have k : ∀ R : O[X], (∀ i, O.valuation ((R.map O.subtype).coeff i) < 1) ↔ R.map (IsLocalRing.residue O) = 0 := fun R => by
    simp only [Polynomial.ext_iff, coeff_map, coeff_zero, period_map_eq_of_normalized]; rfl
  rw [← Polynomial.map_mul, k, Polynomial.map_mul] at h
  rw [k, k]; exact mul_eq_zero.1 h
theorem bounded_doubled_coordinates {x : L} (h : x ∈ O) (n : ¬ O.valuation x < 1) : O.valuation x = 1 := (diagonal_exponent_le_add_one h).eq_of_not_lt n
theorem mem_of_valuation_eq_one {x : L} (h : O.valuation x = 1) : x ∈ O := (O.valuation_le_one_iff x).1 h.le
theorem homogeneous_system_change_of_basis {x y : L} (h : x ∈ O) (h' : O.valuation y < 1) : O.valuation (x * y) < 1 := mul_comm y x ▸ small h' h
theorem valuation_eq_one_of_mul_eq_one {x y : L} (h : x ∈ O) (h' : y ∈ O) (e : O.valuation (x * y) = 1) : O.valuation x = 1 ∧ O.valuation y = 1 :=
  ⟨bounded_doubled_coordinates h fun n => (small n h').ne e, bounded_doubled_coordinates h' fun n => (homogeneous_system_change_of_basis h n).ne e⟩
theorem valuation_mul_of_left_eq_one {x y : L} (h : O.valuation x = 1) : O.valuation (x * y) = O.valuation y := by rw [map_mul, h, one_mul]
theorem mem_of_valuation_one_of_mul_mem {x y : L} (h : O.valuation x = 1) (k : x * y ∈ O) : y ∈ O := (O.valuation_le_one_iff y).1 (valuation_mul_of_left_eq_one h ▸ diagonal_exponent_le_add_one k)
end

theorem coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (D : Derivation R S S) (t : S) (h : D t = 1) (N : ℕ) (u : ∀ k < N, k ≠ 0 → IsUnit (k : S))
    (c : Fin N → S) (hc : ∀ a, D (c a) = 0) (e : ∑ a, c a * t ^ a.1 = 0) : ∀ a, c a = 0 := by
  induction N with
  | zero => exact fun a => a.elim0
  | succ N ih =>
    have := ih (fun k a => u k (by omega)) (fun a => (a.1 + 1 : ℕ) * c a.succ) (fun a => by simp [hc]) (by
      have := congrArg D e
      simp only [Fin.sum_univ_succ, map_add, map_sum, Derivation.leibniz, hc, Derivation.leibniz_pow, h, smul_zero, add_zero, map_zero,
        Fin.val_zero, zero_smul, zero_add, Fin.val_succ, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, mul_one, mul_zero] at this
      exact (Finset.sum_congr rfl fun a _ => by ring).trans this)
    have z : ∀ a : Fin N, c a.succ = 0 := fun a => (u _ (by omega) (by omega)).mul_right_eq_zero.1 (this a)
    exact Fin.cases (by simpa [Fin.sum_univ_succ, z] using e) z
theorem coordinate_derivation_criterion {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (p : ℕ) (u : ∀ k < p, k ≠ 0 → IsUnit (k : S)) (n : ℕ)
    (D : Fin n → Derivation R S S)
    (t : Fin n → S) (h : ∀ i j, D i (t j) = if i = j then 1 else 0) (c : (Fin n → Fin p) → S) (hc : ∀ i a, D i (c a) = 0)
    (e : ∑ a, c a * ∏ i, t i ^ (a i).1 = 0) : ∀ a, c a = 0 := by
  induction n with
  | zero => exact fun a => by rw [Fintype.sum_subsingleton _ a] at e; simpa using e
  | succ n ih =>
    have := coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (D 0) (t 0) (by simp [h]) p u (fun b => ∑ a : Fin n → Fin p, c (Fin.cons b a) * ∏ i, t i.succ ^ (a i).1) (fun b => by
      rw [map_sum]; refine Finset.sum_eq_zero fun a _ => ?_
      rw [Derivation.leibniz, hc, smul_zero, add_zero, Finset.prod_induction _ (D 0 · = 0) (fun a b x y => by simp [x, y]) (by simp)
        fun i _ => by simp [h, (Fin.succ_ne_zero i).symm], smul_zero]) (by
      rw [← e, ← (Fin.consEquiv fun _ => Fin p).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by simp [Fin.consEquiv, Fin.prod_univ_succ]; ring)
    intro a
    rw [← Fin.cons_self_tail a]
    exact ih (fun i => D i.succ) (fun i => t i.succ) (fun i j => by simp [h]) _ (fun i b => hc _ _) (this (a 0)) _
open MvPowerSeries in
theorem smo_100 {σ : Type} [Finite σ] {V : ValuationSubring ℂ} {F : MvPowerSeries σ ℂ} (h0 : MvPowerSeries.constantCoeff F ∈ V)
    (h : ∀ G, CompatibleRingLift V G → MvPowerSeries.constantCoeff G = MvPowerSeries.constantCoeff F →
      ∃ U, CompatibleRingLift V ((G - F) * U) ∧ V.valuation (MvPowerSeries.constantCoeff U) = 1) : CompatibleRingLift V F := by
  classical
  let G : MvPowerSeries σ ℂ := fun a => if F a ∈ V then F a else 0
  have g : CompatibleRingLift V G := fun a => show (if F a ∈ V then F a else 0) ∈ V by split_ifs with k; exacts [k, zero_mem _]
  obtain ⟨U, a, b⟩ := h G g (if_pos h0)
  suffices ∀ i, MvPowerSeries.coeff i (G - F) = 0 from fun i => sub_eq_zero.1 ((map_sub _ G F).symm.trans (this i)) ▸ g i
  intro i
  induction i using WellFoundedLT.induction with | ind i ih =>
  have := a i
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (i, 0) (fun q k n => by
    have k : q.1 + q.2 = i := by simpa using k
    rw [ih q.1 ((k ▸ le_self_add : q.1 ≤ i).lt_of_ne fun z => n (Prod.ext z (by simpa [z] using k))), zero_mul]) (by simp), mul_comm] at this
  have k : MvPowerSeries.coeff i F ∈ V := by simpa using sub_mem (g i) (mem_of_valuation_one_of_mul_mem b this)
  exact (map_sub _ G F).trans (sub_eq_zero.2 (if_pos k))

variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p j : ℕ} {f : T.R} {w : ValuationSubring T.Ω} {A H : Subgroup T.G} {g γ : T.G}
  {s : ℂˣ} {Φ : InvariantTensorStabilizer T}
abbrev co (f : T.R) (k : ℕ) : T.R := (T.recursive_weight_bound f).coeff k
theorem recursive_weight_coeff_sum (f : T.R) : f = ∑ k ∈ Finset.range ((T.recursive_weight_bound f).natDegree + 1), co f k := (weight_polynomial_eval_one f).symm.trans (by simp [eval_eq_sum_range])
theorem valuation_lt_one_of_coefficients {L : Type} [Field L] (ψ : T.R →+* L) {O : ValuationSubring L} (h : ∀ k, O.valuation (ψ (co f k)) < 1) :
    O.valuation (ψ f) < 1 := by rw [recursive_weight_coeff_sum f, map_sum]; exact O.valuation.map_sum_lt one_ne_zero fun k _ => h k
theorem exists_coeff_valuation_one {L : Type} [Field L] (ψ : T.R →+* L) {O : ValuationSubring L} (h : ∀ k, ψ (co f k) ∈ O) (u : O.valuation (ψ f) = 1) :
    ∃ k, O.valuation (ψ (co f k)) = 1 := by_contra fun n => (valuation_lt_one_of_coefficients ψ fun k => valuation_eval_var_lt_one (h k) fun e => n ⟨k, e⟩).ne u
theorem coefficient_mul_convolution (d : T.ideal_tuple_condition j f) (a : T.R) (k : ℕ) : co (a * f) (k + j) = co a k * f := by
  simp only [co, map_mul, weight_eq_monomial d, coeff_mul_monomial]
theorem ideal_tuple_condition_sum {ι : Type} (t : Finset ι) {a : ι → T.R} (h : ∀ i ∈ t, T.ideal_tuple_condition j (a i)) : T.ideal_tuple_condition j (∑ i ∈ t, a i) := fun u x => by
  simp only [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i k => h i k u x
theorem ideal_tuple_condition_sum_prod {ι : Type} (t : Finset ι) {a : ι → T.R} {d : ι → ℕ} (h : ∀ i ∈ t, T.ideal_tuple_condition (d i) (a i)) : T.ideal_tuple_condition (∑ i ∈ t, d i) (∏ i ∈ t, a i) :=
  fun u x => by
    simp only [map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i k => h i k u x
theorem total_degree_sub_le_3 {f' : T.R} (h : T.ideal_tuple_condition j f) (h' : T.ideal_tuple_condition j f') : T.ideal_tuple_condition j (f - f') := fun u x => by
  simp only [map_sub, mul_sub]; exact congrArg₂ _ (h u x) (h' u x)
theorem weight_algebra_map_mul (c : Alg_100) (h : T.ideal_tuple_condition j f) : T.ideal_tuple_condition j (algebraMap Alg_100 T.R c * f) := by simpa using total_degree_mul_le_of_add_le (algebra_map_mem_level_zero c) h
theorem ideal_tuple_pow (i : m.κ) (k : ℕ) : T.ideal_tuple_condition k (m.z i ^ k) := by simpa using total_degree_pow_le_of_mul_le (m.map_zeta_ratio_inv_action i) k
theorem mem_span_of_mem_bounded (h : A ≤ H) (a : f ∈ T.exists_base_coordinates_of_galois_stable_line H) : f ∈ T.exists_base_coordinates_of_galois_stable_line A := fun g k => a g (h k)
theorem mem_fixed_space_bot_1 : f ∈ T.exists_base_coordinates_of_galois_stable_line ⊥ := fun g k => by rw [Subgroup.mem_bot.1 k, map_one]; rfl
theorem bracket_mem_bot_right : f ∈ m.B V ⊥ ↔ IsIntegral (m.A V ⊤) f := m.sum_smul_div_pow_mem.trans (and_iff_right mem_fixed_space_bot_1)
theorem constantZero_1 (h : f ∈ m.B V A) : f ∈ m.B V ⊥ := bracket_mem_bot_right.2 (m.sum_smul_div_pow_mem.1 h).2
theorem convergent_power_series (a : γ ∈ m.Γ) (h : f ∈ m.B V A) : T.ρ γ f ∈ m.B V ⊥ := bracket_mem_bot_right.2 (m.is_integral_group_action a (m.sum_smul_div_pow_mem.1 h).2)
theorem map_mem_valuation_subring_of_integrality (u : m.ValuationIntegralityCriterion V w) (h : f ∈ m.B V A) : T.ι f ∈ w := u.int (m.sum_smul_div_pow_mem.1 h).2
theorem grw (u : m.ValuationIntegralityCriterion V w) (i : f ∈ m.B V A) (h : w.valuation (T.ι f) < 1) (k : ℕ) : w.valuation (T.ι (co f k)) < 1 := by
  let S := integralClosure (m.A V ⊤) T.R
  have c : ∀ (b : S) k, T.ι (co b.1 k) ∈ w := fun b k => map_mem_valuation_subring_of_integrality u (PadicComplexRealization.coeff_recursive_weight_mem (bracket_mem_bot_right.2 b.2) k)
  obtain ⟨q, -, e⟩ := dist_le_of_observable_family_close.T.exists_balanced_affine_rescaling (T.ι.comp (S.val : S →+* T.R)) w fun b => u.int b.2
  let q' : Ideal S :=
    { carrier := {b | ∀ k, w.valuation (T.ι (co b.1 k)) < 1}
      zero_mem' := fun k => by simp [co]
      add_mem' := fun a b k => by simpa [co] using w.valuation.map_add_lt (a k) (b k)
      smul_mem' := fun a b r k => by
        simp only [co, smul_eq_mul, MulMemClass.coe_mul, map_mul, coeff_mul, map_sum]
        exact w.valuation.map_sum_lt one_ne_zero fun t _ => homogeneous_system_change_of_basis (c a _) (r _) }
  haveI : q'.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun n => by simpa [co] using n 0, fun {a b} n => show (∀ k, w.valuation (T.ι (co a.1 k)) < 1) ∨ ∀ k, w.valuation (T.ι (co b.1 k)) < 1 by
    simpa only [coeff_map] using admissible_polynomial_family_estimate ((T.recursive_weight_bound a.1).map T.ι) ((T.recursive_weight_bound b.1).map T.ι) (fun k => coeff_map T.ι k ▸ c a k)
      (fun k => coeff_map T.ι k ▸ c b k) fun k => by rw [← Polynomial.map_mul, ← map_mul, coeff_map]; exact n k⟩
  by_contra n
  refine (Ideal.under_lt_under_of_integral_mem_sdiff (R := m.A V ⊤) (I := q') (J := q) (x := ⟨f, (m.sum_smul_div_pow_mem.1 i).2⟩)
    (fun b r => (e b).2 (valuation_lt_one_of_coefficients T.ι r)) ⟨(e _).2 h, fun r => n (r k)⟩ (integralClosure.isIntegral _)).not_ge fun a r => ?_
  refine (Ideal.span_le.2 ?_ : m.map_aeval_eq_zero_of_ker_le V ⊤ ≤ q'.comap _) ((u a).2.1 ((e _).1 r))
  rintro a ⟨b, l, r⟩ k
  show w.valuation (T.ι (co a.1 k)) < 1
  rw [r, co, weight_eq_monomial (algebra_map_mem_level_zero b), coeff_monomial]
  split_ifs; exacts [(u.valuation_map_lt_one_iff_2 b).2 l, by simp]
theorem transcendence_basis_derivation_estimate (G : PairedRepresentationBounds m V p) (le : A ≤ m.Γ) (u : m.ValuationIntegralityCriterion V w) (a : f ∈ T.exists_base_coordinates_of_galois_stable_line A) (h : T.ι f ∈ w) :
    ∃ e ∈ m.B V A, w.valuation (T.ι e) = 1 ∧ e * f ∈ m.B V A := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨e, b, r, c, d, k⟩ := G.exists_column_choice_for_det_product le u a (ThetaLevelHypotheses A).one_mem one_ne_zero (by simpa using h)
  exact ⟨e, b, d, k ▸ mul_mem c (one_mem _)⟩
theorem projective_image_valuation (G : PairedRepresentationBounds m V p) (le : A ≤ m.Γ) (u : m.ValuationIntegralityCriterion V w) (a : f ∈ T.exists_base_coordinates_of_galois_stable_line A) (h : T.ι f ∈ w) (d : T.ideal_tuple_condition j f) :
    ∃ k, ∃ e ∈ m.B V A, T.ideal_tuple_condition k e ∧ w.valuation (T.ι e) = 1 ∧ e * f ∈ m.B V A := by
  obtain ⟨e, b, c, r⟩ := transcendence_basis_derivation_estimate G le u a h
  obtain ⟨k, t⟩ := exists_coeff_valuation_one T.ι (fun k => map_mem_valuation_subring_of_integrality u (PadicComplexRealization.coeff_recursive_weight_mem b k)) c
  exact ⟨k, _, PadicComplexRealization.coeff_recursive_weight_mem b k, recursive_coeff_mem_1 e k, t, coefficient_mul_convolution d e k ▸ PadicComplexRealization.coeff_recursive_weight_mem r _⟩
theorem coefficient_valuation_lt_one (G : PairedRepresentationBounds m V p) (u : m.ValuationIntegralityCriterion V w) (c : ∀ k, T.ι (co f k) ∈ w) (h : w.valuation (T.ι f) < 1) (k : ℕ) :
    w.valuation (T.ι (co f k)) < 1 := by
  obtain ⟨e, b, d, r⟩ := transcendence_basis_derivation_estimate G bot_le u mem_fixed_space_bot_1 (mem_image_iff_mul_vec_mem h)
  have := admissible_polynomial_family_estimate ((T.recursive_weight_bound e).map T.ι) ((T.recursive_weight_bound f).map T.ι) (fun k => coeff_map T.ι k ▸ map_mem_valuation_subring_of_integrality u (PadicComplexRealization.coeff_recursive_weight_mem b k)) (fun k => coeff_map T.ι k ▸ c k)
    fun k => by rw [← Polynomial.map_mul, ← map_mul, coeff_map]; exact grw u r (by rw [map_mul, valuation_mul_of_left_eq_one d]; exact h) k
  simp only [coeff_map] at this
  exact this.resolve_left (fun n => (valuation_lt_one_of_coefficients T.ι n).ne d) k
def exists_ring_maps_with_nilpotent_images {L : Type} [CommRing L] (ψ : T.R →+* L) (μ : L) : T.R →+* L := (eval₂RingHom ψ μ).comp (T.recursive_weight_bound : T.R →+* T.R[X])
theorem refinement_eq_mul_pow {L : Type} [CommRing L] (ψ : T.R →+* L) (μ : L) (d : T.ideal_tuple_condition j f) : exists_ring_maps_with_nilpotent_images ψ μ f = ψ f * μ ^ j := by simp [exists_ring_maps_with_nilpotent_images, weight_eq_monomial d]
theorem ideal_tuple_map (b : Int_100 s g Φ) : T.ideal_tuple_condition j (Φ f) ↔ T.ideal_tuple_condition j f := by
  refine ⟨fun h u x => ?_, fun h u x => ?_⟩
  · simpa only [b _ f, T.adjoint_commutator_estimate, smul_inv_smul, smul_comm s u] using h u (g⁻¹ • s⁻¹ • x)
  · simp only [b _ f, T.adjoint_commutator_estimate, smul_comm s u]; exact h u _
theorem realization_intertwines_conjugate_action (b : Int_100 s g Φ) (γ : T.G) (f : T.R) : Φ (T.ρ (g * γ * g⁻¹) f) = T.ρ γ (Φ f) := eq_of_agree_on_eigenvectors fun x => by
  simp only [b _ _, eval_action, T.adjoint_commutator_estimate, mul_inv_rev, inv_inv, mul_smul, inv_smul_smul]
theorem fixed_of_conjugate_fixed (b : Int_100 s g Φ) (h : f ∈ T.exists_base_coordinates_of_galois_stable_line A) : Φ f ∈ T.exists_base_coordinates_of_galois_stable_line (H ⊓ exists_alg_equiv_of_fixed_values g A) := fun γ k => by rw [← realization_intertwines_conjugate_action b]; exact congrArg Φ (h _ k.2)
theorem coeff_map_realization (b : Int_100 s g Φ) (f : T.R) (k : ℕ) : co (Φ f) k = Φ (co f k) :=
  (congrArg (coeff · k) (recursive_weight_bound_map (Φ : T.R →+* T.R) (fun _ _ => (ideal_tuple_map b).2) f)).trans (coeff_map _ _)
theorem integral_realization_translate (b : Int_100 s g Φ) (β : T.G) : Int_100 s β (Φ.trans (T.ρ (β⁻¹ * g))) := fun x f => by
  simp only [AlgEquiv.trans_apply, eval_action, b _ _, mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
theorem mem_realization_of_norm_le_one (g : T.G) : Int_100 1 g (T.ρ g⁻¹) := fun x f => by rw [eval_action, inv_inv, one_smul]
theorem subspace_image_mem_open (o : A ∈ T.Op) (g : T.G) : exists_alg_equiv_of_fixed_values g A ∈ T.Op := (T.up _ ((T.up A o).2.2 g⁻¹)).1 _ (by
  rintro _ ⟨a, k, rfl⟩; simpa [Subgroup.mem_comap, mul_assoc] using k)
theorem arithmetic_family_mem (g : T.G) : m.Γ ⊓ exists_alg_equiv_of_fixed_values g m.Γ ∈ T.Op := (T.up _ m.op.1).2.1 _ (subspace_image_mem_open m.op.1 g)

abbrev CartierOperator (H A : Subgroup T.G) := H ⧸ A.subgroupOf H
theorem finite_cartier_operator (le : H ≤ m.Γ) (o : A ∈ T.Op) : Finite (CartierOperator H A) :=
  haveI : (A.subgroupOf H).FiniteIndex := ⟨fun e => m.op.2 A o (Subgroup.relIndex_eq_zero_of_le_right le e)⟩
  Subgroup.finite_quotient_of_finiteIndex
theorem rho_quotient_out_apply (a : f ∈ T.exists_base_coordinates_of_galois_stable_line A) (γ : H) : T.ρ (γ : CartierOperator H A).out f = T.ρ γ f := by
  obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf H) γ
  rw [e]; exact (rho_mul_apply _ _ _).trans (congrArg _ (a _ t.2))
theorem one_out_action_eq_self (a : f ∈ T.exists_base_coordinates_of_galois_stable_line A) : T.ρ ((1 : H) : CartierOperator H A).out f = f := (rho_quotient_out_apply a 1).trans (by simp)
theorem cartier_operator_of_scaled_matrix (a : f ∈ T.exists_base_coordinates_of_galois_stable_line A) (γ : H) (q : CartierOperator H A) : T.ρ γ (T.ρ q.out f) = T.ρ (γ • q).out f := by
  rw [← MulAction.Quotient.coe_smul_out, rho_quotient_out_apply a]; exact (rho_mul_apply _ _ f).symm
theorem fixes_residue_of_fixes_generators [Fintype (CartierOperator H A)] (a : f ∈ T.exists_base_coordinates_of_galois_stable_line A) : ∑ q : CartierOperator H A, T.ρ q.out f ∈ T.exists_base_coordinates_of_galois_stable_line H := fun γ k => by
  rw [map_sum]; exact Fintype.sum_equiv (MulAction.toPerm (⟨γ, k⟩ : H)) _ _ (cartier_operator_of_scaled_matrix a ⟨γ, k⟩)
theorem map_weighted_sum_of_fixed [Fintype (CartierOperator H A)] (a : f ∈ T.exists_base_coordinates_of_galois_stable_line A) (n : ℕ) : (∏ q : CartierOperator H A, (X + C (T.ρ q.out f))).coeff n ∈ T.exists_base_coordinates_of_galois_stable_line H := fun γ k => by
  refine (coeff_map (T.ρ γ : T.R →+* T.R) n).symm.trans (congrArg (coeff · n) ?_)
  rw [Polynomial.map_prod]
  exact Fintype.prod_equiv (MulAction.toPerm (⟨γ, k⟩ : H)) _ _ fun q => by simp [← cartier_operator_of_scaled_matrix a ⟨γ, k⟩ q]
theorem exists_prime_le_of_derivative_det_not_mem (le : H ≤ m.Γ) (b : f ∈ m.B V ⊥) {L : Type} [Field L] (ψ : T.R →+* L) {O : ValuationSubring L}
    (i : ∀ a ∈ m.B V ⊥, ψ a ∈ O) (u : O.valuation (ψ f) = 1) : ∃ h ∈ m.B V H, O.valuation (ψ h) = 1 ∧ (∀ j, T.ideal_tuple_condition j f → ∃ k, T.ideal_tuple_condition k h) ∧
      ∀ J : AddSubmonoid T.R, (∀ γ ∈ H, ∀ a ∈ m.B V ⊥, T.ρ γ f * a ∈ J) → h ∈ J := by
  classical
  obtain ⟨A, o, a⟩ := T.exists_finite_valuation_neighborhood f
  haveI := finite_cartier_operator le o
  haveI := Fintype.ofFinite (CartierOperator H A)
  let r : CartierOperator H A → T.R := fun q => T.ρ q.out f
  have norm_leading_coeff_mul_le : ∀ q, r q ∈ m.B V ⊥ := fun q => convergent_power_series (le q.out.2) b
  let P := ∏ q, (X + C (r q))
  have local_congruence_of_intertwining : P.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _
  have bounded_bilinear_relation_complexity : P.natDegree = Finset.univ.card (α := CartierOperator H A) := by
    rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]; simp
  have c : ∀ k < P.natDegree, P.coeff k = _ := fun k l => Finset.prod_X_add_C_coeff Finset.univ r (bounded_bilinear_relation_complexity ▸ l.le)
  have valuation_det_le_of_span : ∀ k < P.natDegree, P.coeff k ∈ m.B V ⊥ := fun k l => c k l ▸ sum_mem fun t _ => prod_mem fun q _ => norm_leading_coeff_mul_le q
  have e : P.eval (-f) = 0 := by
    rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ((1 : H) : CartierOperator H A)) (by simp [r, one_out_action_eq_self a])
  rw [eval_eq_sum_range, Finset.sum_range_succ, local_congruence_of_intertwining.coeff_natDegree, one_mul] at e
  obtain ⟨k, l, v⟩ : ∃ k < P.natDegree, O.valuation (ψ (P.coeff k)) = 1 := by_contra fun n => by
    have := O.valuation.map_sum_lt (s := Finset.range P.natDegree) (f := fun k => ψ (P.coeff k * (-f) ^ k)) one_ne_zero fun k l => by
      have l := Finset.mem_range.1 l
      rw [map_mul]; exact small (valuation_eval_var_lt_one (i _ (valuation_det_le_of_span k l)) fun z => n ⟨k, l, z⟩) (i _ (pow_mem (neg_mem b) k))
    rw [← map_sum, eq_neg_of_add_eq_zero_left e] at this
    simp [u] at this
  refine ⟨_, m.sum_smul_div_pow_mem.2 ⟨map_weighted_sum_of_fixed a k, bracket_mem_bot_right.1 (valuation_det_le_of_span k l)⟩, v, fun j d => ⟨(Finset.univ.card (α := CartierOperator H A) - k) * j, c k l ▸ ideal_tuple_condition_sum _ fun t z => ?_⟩,
    fun J h => c k l ▸ sum_mem fun t z => ?_⟩
  · simpa [(Finset.mem_powersetCard.1 z).2] using ideal_tuple_condition_sum_prod t (d := fun _ => j) (a := r) fun _ _ => ideal_tuple_condition_action d
  · obtain ⟨q, y⟩ := Finset.card_pos.1 ((Finset.mem_powersetCard.1 z).2 ▸ Nat.sub_pos_of_lt (bounded_bilinear_relation_complexity ▸ l) : 0 < t.card)
    rw [← Finset.mul_prod_erase t r y]
    exact h _ q.out.2 _ (prod_mem fun q _ => norm_leading_coeff_mul_le q)
def valuation_preimage_add_submonoid {L : Type} [Field L] (ψ : T.R →+* L) (O : ValuationSubring L) : AddSubmonoid T.R where
  carrier := {a | O.valuation (ψ a) < 1}
  zero_mem' := by simp
  add_mem' a b := by simpa using O.valuation.map_add_lt a b
theorem aeval_zero_of_universal_vanishing (G : PairedRepresentationBounds m V p) (u : m.ValuationIntegralityCriterion V w) (b : f ∈ m.B V ⊥) (h : ∀ γ ∈ m.Γ, w.valuation (T.ι (T.ρ γ f)) < 1) {x : T.X}
    (k : m.WittCoordinateLift V x) : V.valuation (T.ev x f) < 1 := by_contra fun n => by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨a, c, d, -, e⟩ := exists_prime_le_of_derivative_det_not_mem le_rfl b (T.ev x : T.R →+* ℂ) (fun _ => PadicComplexRealization.eval_mem_of_generators_mem k.1) (bounded_doubled_coordinates (PadicComplexRealization.eval_mem_of_generators_mem k.1 b) n)
  exact (PadicComplexRealization.eval_specialization_eq_eval_1 k.1 ((u ⟨a, G.exi_104 (m.sum_smul_div_pow_mem.1 c).1 (m.sum_smul_div_pow_mem.1 c).2⟩).2.1
    (e (valuation_preimage_add_submonoid T.ι w) fun γ l y z => show w.valuation _ < 1 by rw [map_mul]; exact small (h γ l) (map_mem_valuation_subring_of_integrality u z)))).ne d
theorem rel (G : PairedRepresentationBounds m V p) (o : A ∈ T.Op) {ι : Type} [Fintype ι] (y : ι → T.R) (a : ∀ i, y i ∈ T.exists_base_coordinates_of_galois_stable_line A ∧ T.ideal_tuple_condition j (y i))
    (n : A.relIndex m.Γ < Fintype.card ι) : ∃ (k : ℕ) (c : ι → m.A V ⊤), (∀ i, T.ideal_tuple_condition k (c i).1) ∧ (∃ i, c i ∉ m.map_aeval_eq_zero_of_ker_le V ⊤) ∧
      ∑ i, (c i).1 * y i = 0 := by
  classical
  obtain ⟨-, _, _, _, -, G⟩ := G
  haveI := finite_cartier_operator (m := m) le_rfl o
  haveI := Fintype.ofFinite (CartierOperator m.Γ A)
  obtain ⟨c, e, i, c0⟩ := Fintype.not_linearIndependent_iff.1 fun l : LinearIndependent T.R fun i (q : CartierOperator m.Γ A) => T.ρ q.out (y i) =>
    n.not_ge (l.fintype_card_le_finrank.trans_eq ((Module.finrank_fintype_fun_eq_card _).trans Nat.card_eq_fintype_card.symm))
  obtain ⟨κ, _, t, ⟨l, t1⟩, t2⟩ := m.norm (C (c i))
  simp only [map_C, ← map_prod, C_inj] at t1 t2
  replace t2 := t2 0
  rw [coeff_C_zero, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l), t1] at t2
  set ν := ∏ x ∈ Finset.univ.erase l, (T.ρ (t x) : T.R →+* T.R) (c i)
  have h_loc_2383 : ν ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => (map_ne_zero_iff _ (T.ρ (t x)).injective).2 c0
  obtain ⟨N, lv, b⟩ := m.valuation_polynomial_estimate_of_field_hypotheses fun i => c i * ν
  haveI := finite_cartier_operator (m := m) le_rfl lv.op
  haveI := Fintype.ofFinite (CartierOperator m.Γ N)
  let d := fun i => ∑ q : CartierOperator m.Γ N, T.ρ q.out (c i * ν)
  have d0 : d i ≠ 0 := by
    rw [show d i = _ from Finset.sum_congr rfl fun q _ => t2 _ q.out.2]; simp [c0, h_loc_2383]
  have e : ∑ i, d i * y i = 0 := by
    simp only [d, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q _ => ?_
    have := congrArg (fun u => T.ρ q.out (ν * u)) (congrFun e (q.out⁻¹ : m.Γ))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rho_quotient_out_apply (a _).1, Finset.mul_sum, map_sum, map_mul, Pi.zero_apply, map_zero,
      mul_zero, Subgroup.coe_inv, action_inv_apply] at this ⊢
    exact (Finset.sum_congr rfl fun _ _ => by ring).trans this
  obtain ⟨k, com_109⟩ : ∃ k, co (d i) k ≠ 0 := by_contra fun z => d0 ((recursive_weight_coeff_sum _).trans (Finset.sum_eq_zero fun k _ => by_contra fun u => z ⟨k, u⟩))
  choose x v v1 v2 using fun i => G.continuous_at_gram_of_coordinates (recursive_coeff_mem_2 (fixes_residue_of_fixes_generators (b i)) k)
  obtain ⟨l, analytic_at_of_local_condition, l1⟩ := eval_weighted_homogeneous_scale V (fun i => (x i : ℂ)) ⟨i, fun z => com_109 ((v2 i).trans (by rw [show x i = 0 from Subtype.ext z, zero_smul]))⟩
  have x0 : x l ≠ 0 := fun z => analytic_at_of_local_condition (by simp [z])
  have v3 : ∀ i, algebraMap Alg_100 T.R (x i / x l) * (v i).1 = algebraMap Alg_100 T.R (x l)⁻¹ * co (d i) k := fun i => by
    rw [show co (d i) k = _ from v2 i, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_eq_div]
  refine ⟨k, fun i => ⟨_, m.derivation_variable_mem_supported (c := x i / x l) (by simpa using l1 i)⟩ * v i, fun i => (v3 i).symm ▸ weight_algebra_map_mul _ (recursive_coeff_mem_1 _ k),
    ⟨l, fun z => v1 l ?_⟩, ?_⟩
  · convert z; exact Subtype.ext (by simp [x0])
  have := congrArg (co · (k + j)) e
  simp only [co, map_sum, finsetSum_coeff, map_zero, coeff_zero] at this
  simp only [MulMemClass.coe_mul, v3, mul_assoc, ← Finset.mul_sum, ← coefficient_mul_convolution (a _).2, co, this, mul_zero]

end finite_scale_index.analytic_index_list_1
