import P.PolynomialLogHeightBound_M33156
import P.ExistsDiscriminantLogBound_M75318

set_option autoImplicit false

noncomputable section
namespace NumberFieldPolynomials_1.SchemeSetting_1
open NumberField Height MvPolynomial Module Filter w_arith.V w_arith.FieldPointFunctor
open w_arith.V.EffectiveForm_1 (Bounded_1 Exceptional_1 coordinate_minor)

theorem eventually_bounded_polynomial {σ : Type} (H : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, Bounded_1 g H := by
  filter_upwards [eventually_ge_atTop H.totalDegree,
    eventually_ge_atTop (∑ a ∈ H.support, (H.coeff a).natAbs)] with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

theorem finite_bounded_int_mv_polynomials (σ : Type) [Finite σ] (e : ℕ) : {H : MvPolynomial σ ℤ | Bounded_1 e H}.Finite := by
  classical
  let mon : (σ → Fin (e + 1)) → σ →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have h_monic_17 : ∀ H : MvPolynomial σ ℤ, Bounded_1 e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩, Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial σ ℤ, Bounded_1 e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e := fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine Set.Finite.of_injOn (f := fun H v => H.coeff (mon v))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H hH v _ => ?_)
    (fun H hH H' h_le_7456 h => ?_) (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · have := hcoeff H hH (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := h_monic_17 H hH a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := h_monic_17 H' h_le_7456 a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

theorem exists_polynomial_vanishing_on_exceptional_2 (σ : Type) [Finite σ] (e : ℕ) : ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧
    ∀ (F : Type) [Field F] (x : σ → F), Exceptional_1 e x → aeval x H = 0 := by
  classical
  refine ⟨∏ H ∈ (finite_bounded_int_mv_polynomials σ e).toFinset.erase 0, H, Finset.prod_ne_zero_iff.2 fun H hH => Finset.ne_of_mem_erase hH,
    ?_⟩
  rintro F _ x ⟨H, h0, hb, hx⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h0, (Set.Finite.mem_toFinset _).2 hb⟩) hx

variable {m : ℕ}

def exi_109 (m : ℕ) : Fin (m + 3) → MvPolynomial (Fin m ⊕ Empty) ℤ :=
  Fin.cons 0 (Fin.cons 0 (Fin.cons 1 fun k => X (.inl k)))

theorem weight_zero_of_lifted_basis : exi_109 m 0 = 0 := rfl
theorem generic_point_one_eq_zero : exi_109 m 1 = 0 := rfl
theorem generic_point_two_eq_one : exi_109 m 2 = 1 := rfl
theorem generic_point_embedding_eq_variable (k : Fin m) : exi_109 m (exists_embedding_transcendental_image k) = X (.inl k) := rfl

theorem fin_cases_endpoints {P : Fin (m + 3) → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h : ∀ k, P (exists_embedding_transcendental_image k)) (j : Fin (m + 3)) :
    P j := Fin.cases h0 (Fin.cases h1 (Fin.cases h2 h)) j

theorem strict_mono_embedding_parameters : StrictMono (exists_embedding_transcendental_image (m := m)) := fun _ _ h => by simpa [exists_embedding_transcendental_image] using h

theorem normalized_point_eq_indicator (s : Fin m) (j : Fin (m + 3)) :
    pderiv (.inl s) (exi_109 m j) = if j = exists_embedding_transcendental_image s then 1 else 0 := by
  have h2 : (2 : Fin (m + 3)) ≠ exists_embedding_transcendental_image s := fun h => by
    have := congrArg Fin.val h
    rw [Fin.val_two] at this
    simp [exists_embedding_transcendental_image] at this
  have h0 : (0 : Fin (m + 3)) ≠ exists_embedding_transcendental_image s := (Fin.succ_ne_zero s.succ.succ).symm
  induction j using fin_cases_endpoints with
  | h0 => rw [if_neg h0, weight_zero_of_lifted_basis, map_zero]
  | h1 => rw [if_neg (one_lt_embedding_parameter s).ne, generic_point_one_eq_zero, map_zero]
  | h2 => rw [if_neg h2, generic_point_two_eq_one, pderiv_one]
  | h k =>
    rw [generic_point_embedding_eq_variable]
    by_cases hk : k = s
    · rw [hk, pderiv_X_self, if_pos rfl]
    · rw [pderiv_X_of_ne (Sum.inl_injective.ne hk), if_neg (strict_mono_embedding_parameters.injective.ne hk)]

def finsum_over_fiber_eq_base_add_ite (F : Type) [Field F] (s : Fin m) (q : Fin m × Fin (m + 3)) : F :=
  (if exists_embedding_transcendental_image q.1 = exists_embedding_transcendental_image s then 1 else 0) - if q.2 = exists_embedding_transcendental_image s then 1 else 0

theorem coordinate_minor_eq_inverse_product {F : Type} [Field F] (u : Fin m × Fin (m + 3) → F) (p : Fin m → Fin (m + 3))
    (hp : ∀ k, p k < exists_embedding_transcendental_image k) : coordinate_minor u (finsum_over_fiber_eq_base_add_ite F) (fun k => (k, p k)) = (∏ k, u (k, p k))⁻¹ := by
  rw [coordinate_minor, Matrix.det_of_upperTriangular, ← Finset.prod_inv_distrib]
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [Matrix.of_apply, finsum_over_fiber_eq_base_add_ite, if_pos rfl, if_neg (hp k).ne, sub_zero, one_div]
  · intro s t h
    have h' : exists_embedding_transcendental_image t < exists_embedding_transcendental_image s := strict_mono_embedding_parameters h
    rw [Matrix.of_apply, finsum_over_fiber_eq_base_add_ite, if_neg h'.ne, if_neg ((hp t).trans h').ne, sub_zero, zero_div]

theorem polynomial_bound_of_log_height {E : ℕ → ℕ} (hQ : polynomial_log_height_bound E) (m : ℕ) : local_height_le_sum_add_discriminant_term m := by
  obtain ⟨g, ⟨hcard, hg⟩, hb, hb1⟩ := (((eventually_ge_atTop
    (Fintype.card (Fin m ⊕ Empty) + Fintype.card (Fin m × Fin (m + 3)))).and (eventually_ge_atTop (2 * m))).and
    ((eventually_all.2 fun q : Fin m × Fin (m + 3) => eventually_bounded_polynomial (exi_109 m (exists_embedding_transcendental_image q.1) - exi_109 m q.2)).and
      (eventually_bounded_polynomial (1 : MvPolynomial (Fin m ⊕ Empty) ℤ)))).exists
  obtain ⟨H, h_ne_zero_173, hH⟩ := exists_polynomial_vanishing_on_exceptional_2 (Fin m) (E g)
  refine ⟨H, E g, h_ne_zero_173, fun F _ _ z z0 map_zeta_ratio_inv_action determinant_product_equations_of_fintype hz a b ha hb' => ?_⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ j, aeval (Sum.elim (fun k => z (exists_embedding_transcendental_image k)) fun e : Empty => e.elim) (exi_109 m j) = z j := fun j => by
    induction j using fin_cases_endpoints with
    | h0 => rw [z0, weight_zero_of_lifted_basis, map_zero]
    | h1 => rw [map_zeta_ratio_inv_action, generic_point_one_eq_zero, map_zero]
    | h2 => rw [determinant_product_equations_of_fintype, generic_point_two_eq_one, map_one]
    | h k => rw [generic_point_embedding_eq_variable, aeval_X, Sum.elim_inl]
  have hQ' := hQ g (Fin m) Empty (Fin m × Fin (m + 3)) (fun e => e.elim)
    (fun q => exi_109 m (exists_embedding_transcendental_image q.1) - exi_109 m q.2) (fun _ => 1) hcard (fun e => e.elim) (fun q => ⟨hb q, hb1⟩)
    F (Sum.elim (fun k => z (exists_embedding_transcendental_image k)) fun e => e.elim)
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim) (fun q => z (exists_embedding_transcendental_image q.1) - z q.2) (finsum_over_fiber_eq_base_add_ite F)
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun q => by simp [exists_ad_nilpotent_eigenvector_of_row_pairings])
    (fun s q => by simp [finsum_over_fiber_eq_base_add_ite, Fintype.sum_sum_type, normalized_point_eq_indicator, apply_ite (aeval _)])
  have h_loc_2793 := fun v => coordinate_minor_eq_inverse_product (fun q => z (exists_embedding_transcendental_image q.1) - z q.2) (a v) fun k => (ha v k).1
  have h_loc_13515 := fun w => coordinate_minor_eq_inverse_product (fun q => z (exists_embedding_transcendental_image q.1) - z q.2) (b w) fun k => (hb' w k).1
  have h := hQ'.resolve_left (fun h => hz (hH F _ h)) (fun v k => (k, a v k)) (fun w k => (k, b w k))
    (fun v => by rw [h_loc_2793]; exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (ha v k).2))
    (fun w => by rw [h_loc_13515]; exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (hb' w k).2))
  simp only [adelic_height, h_loc_2793, h_loc_13515, Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero] at h
  have hε : 1 / ((g : ℝ) + 1) ≤ 1 / (2 * m + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hg)
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add
    (mul_le_mul_of_nonneg_right hε (Finset.sum_nonneg fun k _ => zero_le_logHeight₁ _)) le_rfl))
  rw [local_place_height]
  congr!

end NumberFieldPolynomials_1.SchemeSetting_1
