import P.ExistsIntegralAdjointSeparator_M70861

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace finite_scale_index.integer_exponent_data.W
open Polynomial Set Function finite_scale_index.exists_large_orbit_image_subset finite_scale_index.valuation_polynomial_data_1
variable {a : AnalyticDomainData} {k j : ℕ} {h : a.H} {γ : a.G}

def scaled_from_cols_weight_le {F M : Type} [CommRing F] [CommRing M] (π : F →+* M) (u : M) : F[X] →+* M[X] :=
  (compRingHom (C u * X)).comp (mapRingHom π)
theorem coeff_scaled_polynomial {F M : Type} [CommRing F] [CommRing M] (π : F →+* M) (u : M) (P : F[X]) (i : ℕ) :
    (scaled_from_cols_weight_le π u P).coeff i = π (P.coeff i) * u ^ i := by simp [scaled_from_cols_weight_le]
theorem scaled_map_monomial {F M : Type} [CommRing F] [CommRing M] (π : F →+* M) (u : M) (x : F) (i : ℕ) :
    scaled_from_cols_weight_le π u (monomial i x) = monomial i (π x * u ^ i) := Polynomial.ext fun l => by
  rw [coeff_scaled_polynomial, coeff_monomial, coeff_monomial]
  split_ifs with e <;> simp [e]
theorem dependent_pair_germ_bound {Q : a.H[X]} (h : ∀ y (s : ℂˣ), Q.eval₂ (a.ev y).toRingHom s = 0) : Q = 0 := Polynomial.ext fun i => aeval_ad_mul_vec_eq_zero_descends fun y => by
  simpa using congrArg (fun p : ℂ[X] => p.coeff i) (eq_zero_of_infinite_isRoot (Q.map (a.ev y).toRingHom)
    ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s v => (eval_map _ _).trans (h y (Units.mk0 s v))))

namespace paired_coordinate_locus_1
variable (S : paired_coordinate_locus_1 a k)
theorem integral_weight_const (c : Alg_100) : S.integral_weight_condition (k * 0) (algebraMap Alg_100 _ c) (algebraMap ℂ _ c.1) := by
  rw [integral_weight_condition, mul_zero, pow_zero, mul_one, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]; rfl
def R : Subalgebra Alg_100 S.F[X] :=
  { (mapRingHom S.ι).range.comap (scaled_from_cols_weight_le S.ψ (S.ω ^ k)) with
    algebraMap_mem' := fun c => ⟨C (algebraMap ℂ _ c.1), (map_C _).trans ((congrArg C ((S.integral_weight_const c).trans (by
      rw [pow_mul]))).trans (scaled_map_monomial _ _ _ 0).symm)⟩ }
theorem exists_polynomial_lift_2 : ∃ r : S.R →+* a.H[X], ∀ P, (r P).map S.ι = scaled_from_cols_weight_le S.ψ (S.ω ^ k) P.1 :=
  factorial_mem_prime_of_log_norm_bound (α := mapRingHom S.ι) (map_injective _ S.inj) ((scaled_from_cols_weight_le S.ψ (S.ω ^ k)).comp S.R.val.toRingHom) fun P => P.2
def r : S.R →+* a.H[X] := S.exists_polynomial_lift_2.choose
variable {S} {x : S.F} {P : S.R} {π π' : S.F →+* S.F}
theorem mem_place_ring_iff {P : S.F[X]} : P ∈ S.R ↔ ∀ i, ∃ h, S.integral_weight_condition (k * i) (P.coeff i) h :=
  (lifts_iff_coeff_lifts (f := S.ι) _).trans (forall_congr' fun i => by rw [coeff_scaled_polynomial, ← pow_mul]; rfl)
theorem integral_weight_coeff (P : S.R) (i : ℕ) : S.integral_weight_condition (k * i) (P.1.coeff i) ((S.r P).coeff i) := by
  rw [integral_weight_condition, ← coeff_map, pow_mul, ← coeff_scaled_polynomial]; exact congrArg (·.coeff i) (S.exists_polynomial_lift_2.choose_spec P)
theorem integral_weight_condition.co (u : S.integral_weight_condition (k * j) x h) (i : ℕ) : S.integral_weight_condition (k * i) ((monomial j x).coeff i) ((monomial j h).coeff i) := by
  rw [coeff_monomial, coeff_monomial]
  split_ifs with e
  exacts [e ▸ u, by simp [integral_weight_condition]]
def integral_weight_condition.compare_compatible_matrix_images (u : S.integral_weight_condition (k * j) x h) : S.R := ⟨monomial j x, mem_place_ring_iff.2 fun i => ⟨_, u.co i⟩⟩
theorem eq_sum_coefficient_images (P : S.R) : P = ∑ i ∈ Finset.range (P.1.natDegree + 1), (integral_weight_coeff P i).compare_compatible_matrix_images :=
  Subtype.ext (P.1.as_sum_range.trans (map_sum S.R.val (fun i => (integral_weight_coeff P i).compare_compatible_matrix_images) _).symm)
theorem is_integral_div_pow_of_chart {P : S.F[X]} (h : IsIntegral S.R P) : P ∈ S.R := mem_place_ring_iff.2 fun i => by
  let := Polynomial.algebra a.H S.M
  have := (h.map_of_comp_eq S.r (scaled_from_cols_weight_le S.ψ (S.ω ^ k)) (RingHom.ext S.exists_polynomial_lift_2.choose_spec)).coeff i
  rw [coeff_scaled_polynomial, ← pow_mul] at this
  exact IsIntegrallyClosed.isIntegral_iff.1 this
theorem exists_nonzero_subring_polynomial_denominator (P : S.F[X]) : ∃ g : S.R, g.1 ≠ 0 ∧ P * g ∈ S.R := by
  induction P using Polynomial.induction_on' with
  | add _ _ u v =>
    obtain ⟨g, symmetric_shear_conjugation, u⟩ := u
    obtain ⟨f, pair_eq_code_of_equality, v⟩ := v
    exact ⟨g * f, mul_ne_zero symmetric_shear_conjugation pair_eq_code_of_equality, by
      convert add_mem (mul_mem u f.2) (mul_mem v g.2) using 1
      rw [MulMemClass.coe_mul]; ring⟩
  | monomial j x =>
    obtain ⟨-, -, -, y, h, frame_residual, r, -⟩ := S.exists_fixed_tripotent_of_idempotent
    obtain ⟨i, b, exi_122, ⟨_, u⟩, _, v⟩ := S.den_mul_entry_dvd (x / y ^ j)
    refine ⟨u.compare_compatible_matrix_images, (monomial_eq_zero_iff _ _).not.2 exi_122, ?_⟩
    convert mul_mem (r.pow j).compare_compatible_matrix_images.2 v.compare_compatible_matrix_images.2 using 1
    simp only [integral_weight_condition.compare_compatible_matrix_images, monomial_mul_monomial, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero j frame_residual)]
variable (S)
def X (_ : paired_coordinate_locus_1 a k) : Type := ℂˣ × a.Y
def bounded_doubled_coordinates (γ : a.G) (y : a.Y) : ℂˣ := Units.mk0 _ (cocycle_eval_ne_zero S.automorphy_factor_action γ (γ • y)) ^ k
instance : MulAction ℂˣ S.X where
  smul s x := (s * x.1, x.2)
  one_smul _ := Prod.ext (one_mul _) rfl
  mul_smul _ _ _ := Prod.ext (mul_assoc _ _ _) rfl
theorem period_isogeny_mul (γ β : a.G) (y : a.Y) : S.bounded_doubled_coordinates (γ * β) y = S.bounded_doubled_coordinates β y * S.bounded_doubled_coordinates γ (β • y) := Units.ext (by
  simp [bounded_doubled_coordinates, S.automorphy_factor_action.2, mul_smul, a.eval_smul_1, mul_pow, mul_comm])
instance : MulAction a.G S.X where
  smul γ x := (x.1 / S.bounded_doubled_coordinates γ x.2, γ • x.2)
  one_smul _ := Prod.ext (div_eq_self.2 (Units.ext (by simp [bounded_doubled_coordinates, S.automorphy_factor_action.1]))) (one_smul _ _)
  mul_smul _ _ _ := Prod.ext ((congrArg _ (S.period_isogeny_mul _ _ _)).trans (div_div _ _ _).symm) (mul_smul _ _ _)
variable {S}
theorem reduce_monomial (u : S.integral_weight_condition (k * j) x h) (e : P.1 = monomial j x) : S.r P = monomial j h :=
  Polynomial.ext fun i => ((integral_weight_coeff P i).eq (u.co i)).2 (congrArg (·.coeff i) e)
def ev (y : S.X) : S.R →ₐ[Alg_100] ℂ := ⟨(eval₂RingHom (a.ev y.2).toRingHom y.1.1).comp S.r, fun c =>
  (congrArg (eval₂ _ _) (reduce_monomial (S.integral_weight_const c) rfl)).trans ((eval₂_C _ _).trans ((a.ev y.2).commutes _))⟩
theorem eval_monomial_section_1 (u : S.integral_weight_condition (k * j) x h) (e : P.1 = monomial j x) (y : S.X) : ev y P = a.ev y.2 h * y.1.1 ^ j :=
  (congrArg (eval₂ _ _) (reduce_monomial u e)).trans (eval₂_monomial _ _)
theorem coefficient_bound_of_algebraic_independence : SurjectiveParabolicLieEndomorphism j (ev · P) ↔ ∃ x h, S.integral_weight_condition (k * j) x h ∧ P.1 = monomial j x := by
  refine ⟨fun u => ⟨_, _, integral_weight_coeff P j, Polynomial.ext fun i => ?_⟩, fun ⟨x, h, u, e⟩ s y => ?_⟩
  · have := sub_eq_zero.1 (dependent_pair_germ_bound (Q := S.r P - monomial j ((S.r P).eval 1)) fun y s => by
      rw [eval₂_sub, eval₂_monomial, ← eval₂_at_one, mul_comm, sub_eq_zero]
      exact (congrArg (fun t : ℂˣ => eval₂ _ t.1 _) (mul_one s).symm).trans (u s (1, y)))
    rw [coeff_monomial]
    split_ifs with e
    exacts [e ▸ rfl, (integral_weight_coeff P i).z.1 (by rw [this, coeff_monomial, if_neg e])]
  · simp only [eval_monomial_section_1 u e]
    exact (congrArg _ (mul_pow _ _ _)).trans (mul_left_comm _ _ _)
theorem algebraic_independent_of_adjoin_eq_top (s : Set S.R) (h : LinearIndepOn Alg_100 id s) : LinearIndepOn ℂ (fun f x => ev x f) s :=
  linearIndepOn_iff'.2 fun t c u e i m => (Module.forall_dual_apply_eq_zero_iff Alg_100 _).1 fun Λ => by
    have := dependent_pair_germ_bound (Q := ∑ b ∈ t, C (algebraMap ℂ _ (c b)) * S.r b) fun y s => by
      rw [eval₂_finsetSum]
      refine (Finset.sum_congr rfl fun b _ => ?_).trans ((Finset.sum_apply (show S.X from (s, y)) t _).symm.trans (congrFun e _))
      rw [eval₂_mul, eval₂_C]
      exact congrArg (· * _) ((a.ev y).commutes _)
    refine linearIndepOn_iff'.1 h t (fun b => Λ (c b)) u (Subtype.ext (Polynomial.ext fun l => ?_)) i m
    simpa using algebraic_dependence_over_tower (fun b => integral_weight_coeff b l) (s := t) (c := c) (by
      simpa [Algebra.smul_def] using congrArg (·.coeff l) this) Λ
abbrev exists_ring_maps_with_nilpotent_images (π : S.F →+* S.F) : S.F[X] →+* S.F[X] := scaled_from_cols_weight_le π (S.exists_section_derivative_matrix π ^ k)
theorem map_polynomial_map {h_loc_23874 : S.F →+* S.F} (e : ∀ x, π (π' x) = h_loc_23874 x) (P : S.F[X]) : exists_ring_maps_with_nilpotent_images π (exists_ring_maps_with_nilpotent_images π' P) = exists_ring_maps_with_nilpotent_images h_loc_23874 P :=
  Polynomial.ext fun i => by
    rw [coeff_scaled_polynomial, coeff_scaled_polynomial, coeff_scaled_polynomial, show S.exists_section_derivative_matrix h_loc_23874 = S.exists_section_derivative_matrix π * π (S.exists_section_derivative_matrix π') by simp only [exists_section_derivative_matrix, ← e]; exact S.weighted_determinant_map π _, ← e]
    simp only [map_mul, map_pow]
    ring
theorem refinement_eq_self {P : S.F[X]} (e : ∀ b, π (S.t b) = S.t b) (e' : ∀ i, π (P.coeff i) = P.coeff i) : exists_ring_maps_with_nilpotent_images π P = P :=
  Polynomial.ext fun i => by simp [coeff_scaled_polynomial, S.derivative_matrix_eq_one_of_fixes e, e']
def algebraic_adjoin_of_dimension_gap (e : ∀ x, π (π' x) = x) (e' : ∀ x, π' (π x) = x) (m : ∀ P ∈ S.R, exists_ring_maps_with_nilpotent_images π P ∈ S.R) (m' : ∀ P ∈ S.R, exists_ring_maps_with_nilpotent_images π' P ∈ S.R) :
    S.R ≃+* S.R := .ofRingHom ((exists_ring_maps_with_nilpotent_images π).restrict _ _ m) ((exists_ring_maps_with_nilpotent_images π').restrict _ _ m')
  (RingHom.ext fun P => Subtype.ext ((map_polynomial_map (h_loc_23874 := .id _) e P.1).trans (refinement_eq_self (fun _ => rfl) fun _ => rfl)))
  (RingHom.ext fun P => Subtype.ext ((map_polynomial_map (h_loc_23874 := .id _) e' P.1).trans (refinement_eq_self (fun _ => rfl) fun _ => rfl)))
theorem action_comp_apply (γ β : a.G) (x : S.F) : S.π γ (S.π β x) = S.π (γ * β) x := S.ψ.injective (by simp [S.map_action])
theorem action_one (x : S.F) : S.π 1 x = x := S.ψ.injective (by simp [S.map_action])
theorem action_algebra_map (γ : a.G) (c : Alg_100) : S.π γ (algebraMap Alg_100 _ c) = algebraMap Alg_100 _ c := S.ψ.injective (by
  rw [S.map_action, ← IsScalarTower.algebraMap_apply]; exact (S.ρ γ).commutes c.1)
theorem action_preserves_ring (γ : a.G) : ∀ P ∈ S.R, exists_ring_maps_with_nilpotent_images (S.π γ) P ∈ S.R := fun P u => mem_place_ring_iff.2 fun i => ⟨_, by
  rw [coeff_scaled_polynomial, ← pow_mul]; exact (integral_weight_coeff ⟨P, u⟩ i).height_estimate_of_quartic_duplication γ⟩
theorem local_parameter_commutes_map (c : Alg_100) : exists_ring_maps_with_nilpotent_images π (algebraMap Alg_100 _ c) = C (π (algebraMap Alg_100 _ c)) := (scaled_map_monomial _ _ _ 0).trans (by simp)
theorem fixed_of_invariant_fraction {A : Subgroup a.G} {w : ℕ} {f g : a.H} (u : a.OrthogonalTripotentDecomposition A w f) (v : a.OrthogonalTripotentDecomposition A w g) (n : g ≠ 0) (e : S.ψ x * S.ι g = S.ι f)
    (m : γ ∈ A) : S.π γ x = x := S.ψ.injective (mul_right_cancel₀ (S.eval_ne_zero_iff_eventually n) (by
  rw [e, ← u γ m, ← v γ m, map_mul, map_mul, ← S.action_algebra_map_1, ← S.action_algebra_map_1, ← e, map_mul, S.map_action, mul_left_comm]))
variable (S)
def galois_action : a.G →* (S.R ≃ₐ[Alg_100] S.R) := .mk' (fun γ => .ofRingEquiv (f := algebraic_adjoin_of_dimension_gap (fun x => by rw [action_comp_apply, mul_inv_cancel, action_one])
  (fun x => by rw [action_comp_apply, inv_mul_cancel, action_one]) (action_preserves_ring γ) (action_preserves_ring γ⁻¹)) fun c => Subtype.ext ((local_parameter_commutes_map c).trans
    (congrArg C (action_algebra_map γ c)))) fun γ β => AlgEquiv.ext fun P => Subtype.ext (map_polynomial_map (action_comp_apply γ β) P.1).symm
theorem section_derivative_monomial (γ : a.G) (e : P.1 = monomial j x) : (S.galois_action γ P).1 = monomial j (S.π γ x * S.exists_section_derivative_matrix (S.π γ) ^ (k * j)) :=
  (congrArg (exists_ring_maps_with_nilpotent_images (S.π γ)) e).trans (by rw [scaled_map_monomial, pow_mul])
theorem eval_smul_transform (γ : a.G) (P : S.R) (y : S.X) : ev (γ • y) (S.galois_action γ P) = ev y P := by
  rw [eq_sum_coefficient_images P, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial_section_1 ((integral_weight_coeff P i).height_estimate_of_quartic_duplication γ) (S.section_derivative_monomial γ rfl), eval_monomial_section_1 (integral_weight_coeff P i) rfl]
  show a.ev (γ • y.2) _ * (y.1 / S.bounded_doubled_coordinates γ y.2).1 ^ i = _
  have := cocycle_eval_ne_zero S.automorphy_factor_action γ (γ • y.2)
  simp only [map_mul, map_pow, a.eval_smul_1, bounded_doubled_coordinates, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_mk0, div_pow, ← pow_mul]
  field_simp
theorem exists_finite_valuation_neighborhood (P : S.R) : ∃ A ∈ a.Op, ∀ γ ∈ A, S.galois_action γ P = P := by
  obtain ⟨A, w, g, u, h⟩ := S.den (Sum.elim S.t fun i => P.1.coeff i) (Finset.univ.disjSum P.1.support)
  have q := fun γ (m : γ ∈ A) i v => (h i v).elim fun f e => fixed_of_invariant_fraction e.1.2.1 u.2.1 u.2.2 e.2 m
  refine ⟨A, u.1, fun γ m => Subtype.ext (refinement_eq_self (P := P.1) (fun b => q γ m (.inl b) (by simp)) fun i => ?_)⟩
  by_cases z : P.1.coeff i = 0
  exacts [by rw [z, map_zero], q γ m (.inr i) (by simpa using z)]
abbrev Ω := FractionRing S.F[X]
abbrev e : S.F[X] →+* S.Ω := algebraMap _ _
theorem affine_derivative_ne_zero {P : S.F[X]} (h : P ≠ 0) : S.e P ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 h
theorem exists_valuation_extension_adjoin : IsFractionRing S.R S.Ω := .of_field _ _ fun z => by
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective S.F[X] z
  obtain ⟨f, pair_eq_code_of_equality, u⟩ := exists_nonzero_subring_polynomial_denominator p
  obtain ⟨g, symmetric_shear_conjugation, v⟩ := exists_nonzero_subring_polynomial_denominator q
  refine ⟨⟨_, mul_mem u g.2⟩, ⟨_, mul_mem v f.2⟩, ?_⟩
  show _ = S.e (p * f * g) / S.e (q * g * f)
  rw [mul_assoc, mul_assoc, mul_comm g.1, map_mul, map_mul _ q, mul_div_mul_right _ _ (S.affine_derivative_ne_zero (mul_ne_zero pair_eq_code_of_equality symmetric_shear_conjugation))]
theorem isi_100 : IsIntegrallyClosed S.R := by
  have := S.exists_valuation_extension_adjoin
  refine (isIntegrallyClosed_iff S.Ω).2 fun {z} u => ?_
  obtain ⟨P, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (u.tower_top (A := S.F[X]))
  exact ⟨⟨P, is_integral_div_pow_of_chart (isIntegral_algebraMap_iff.1 u)⟩, rfl⟩
theorem monomial_ratio_eq_map_div (j : ℕ) (x y : S.F) : S.e (monomial j x) / S.e (monomial j y) = (S.e.comp C) (x / y) := by
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_mul,
    mul_div_mul_right _ _ (S.affine_derivative_ne_zero (pow_ne_zero _ X_ne_zero)), map_div₀]
  rfl
theorem mem_range_iff_exists_quotient (z : S.Ω) : z ∈ (S.e.comp C).range ↔ ∃ (j : ℕ) (f g : S.R), SurjectiveParabolicLieEndomorphism j (ev · f) ∧ SurjectiveParabolicLieEndomorphism j (ev · g) ∧ z = S.e f / S.e g := by
  refine ⟨?_, fun ⟨j, f, g, u, v, e⟩ => ?_⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨j, b, exi_122, ⟨_, u⟩, _, v⟩ := S.den_mul_entry_dvd x
    exact ⟨j, v.compare_compatible_matrix_images, u.compare_compatible_matrix_images, coefficient_bound_of_algebraic_independence.2 ⟨_, _, v, rfl⟩, coefficient_bound_of_algebraic_independence.2 ⟨_, _, u, rfl⟩, ((S.monomial_ratio_eq_map_div j _ b).trans (by
      rw [mul_div_cancel_right₀ _ exi_122])).symm⟩
  obtain ⟨x, -, -, u⟩ := coefficient_bound_of_algebraic_independence.1 u
  obtain ⟨y, -, -, v⟩ := coefficient_bound_of_algebraic_independence.1 v
  exact ⟨x / y, by rw [e, u, v, monomial_ratio_eq_map_div]⟩
theorem is_transcendence_basis_sum_elim : ∃ d : Module.Basis (Fin a.n) S.F (Derivation ℤ S.F S.F), ∀ p y, d p y = S.D p y := by
  let d : Fin a.n → Derivation ℤ S.F S.F := fun p => .mk' (AddMonoidHom.mk' _ (S.co.aev_100 p).1).toIntLinearMap
    fun x y => ((S.co.aev_100 p).2 x y).trans (congrArg _ (mul_comm _ _))
  have s : ∀ (c : Fin a.n → S.F) y, (∑ p, c p • d p) y = ∑ p, c p * S.D p y := fun c y =>
    (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun p => c p • d p) _) y).trans (Finset.sum_apply _ _ _)
  exact ⟨.mk (v := d) (Fintype.linearIndependent_iff.2 fun c e b => by simpa [e, S.co.dt] using (s c (S.t b)).symm)
    fun δ _ => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun b => δ (S.t b), Derivation.ext fun y => (s _ y).trans
      (S.co.value_direct_sum_ge_log_card (i := .id _) ⟨by simp, by simp [mul_comm]⟩ injective_id y).symm⟩,
    fun p y => by rw [Module.Basis.mk_apply]; rfl⟩
theorem exists_uniform_matrix_bounds : ∃ q : S.R × S.Fˣ, SurjectiveParabolicLieEndomorphism 1 (ev · q.1) ∧ q.1.1 * C q.2.1 = .X := by
  obtain ⟨-, -, -, y, h, frame_residual, r, -⟩ := S.exists_fixed_tripotent_of_idempotent
  exact ⟨((r.pow 1).compare_compatible_matrix_images, (Units.mk0 y frame_residual)⁻¹), coefficient_bound_of_algebraic_independence.2 ⟨_, _, r.pow 1, rfl⟩, by simp [integral_weight_condition.compare_compatible_matrix_images, monomial_mul_C, frame_residual]; rfl⟩
def T : CompatibleLevelOperators where
  X := S.X
  R := S.R
  isi_100 := S.isi_100
  ev := ev
  transfer_invariant_valuation_predicate f := ⟨_, _, fun i => coefficient_bound_of_algebraic_independence.2 ⟨_, _, integral_weight_coeff f i, rfl⟩, eq_sum_coefficient_images f⟩
  ind := algebraic_independent_of_adjoin_eq_top
  Ω := S.Ω
  exists_valuation_extension_adjoin := S.exists_valuation_extension_adjoin
  F := S.F
  φ := S.e.comp C
  mem_range_iff_exists_quotient := S.mem_range_iff_exists_quotient
  G := a.G
  adjoint_commutator_estimate _ _ _ := Prod.ext (mul_div_assoc _ _ _) rfl
  ρ := S.galois_action
  eval_smul_transform := S.eval_smul_transform
  Op := a.Op
  up := a.up
  exists_finite_valuation_neighborhood := S.exists_finite_valuation_neighborhood
  n := a.n
  k := k
  kpos := S.exists_fixed_tripotent_of_idempotent.1
  d := S.is_transcendence_basis_sum_elim.choose
  ν := S.exists_uniform_matrix_bounds.choose.1
  denominator_ne_zero_and_spec := ⟨fun z => X_ne_zero (S.exists_uniform_matrix_bounds.choose_spec.2.symm.trans (by rw [z]; exact zero_mul _)), S.exists_uniform_matrix_bounds.choose_spec.1⟩
  h := S.exists_uniform_matrix_bounds.choose.2
theorem compact_chart_density_gluing (y : Fin a.n → S.F) : S.T.compact_chart_density_gluing y = S.e (monomial 1 (S.det_eq_vandermonde_sum y ^ k)) := by
  show S.e S.exists_uniform_matrix_bounds.choose.1.1 * S.e (C (S.exists_uniform_matrix_bounds.choose.2.1 * (Matrix.of fun p b => S.is_transcendence_basis_sum_elim.choose p (y b)).det ^ k)) = _
  rw [← map_mul, C_mul, ← mul_assoc, S.exists_uniform_matrix_bounds.choose_spec.2, mul_comm, C_mul_X_eq_monomial]
  simp only [S.is_transcendence_basis_sum_elim.choose_spec, det_eq_vandermonde_sum]
theorem automorphism_compatible_of_map_constants {σ : ℂ ≃+* ℂ} {Φ : S.R ≃+* S.R} (h : ∀ P, (Φ P).1 = exists_ring_maps_with_nilpotent_images π P.1)
    (c : ∀ c : Alg_100, ∃ c' : Alg_100, c'.1 = σ c ∧ π (algebraMap Alg_100 _ c) = algebraMap Alg_100 _ c') : S.T.compatible_automorphisms σ Φ := by
  have := S.exists_valuation_extension_adjoin
  have q : ∀ P, IsFractionRing.ringEquivOfRingEquiv Φ (S.e P) = S.e (exists_ring_maps_with_nilpotent_images π P) := fun P => by
    obtain ⟨g, symmetric_shear_conjugation, u⟩ := exists_nonzero_subring_polynomial_denominator P
    have i : ∀ f : S.R, IsFractionRing.ringEquivOfRingEquiv Φ (S.e f) = S.e (exists_ring_maps_with_nilpotent_images π f) := fun f =>
      (IsFractionRing.ringEquivOfRingEquiv_algebraMap Φ f).trans (congrArg S.e (h f))
    have := i ⟨_, u⟩
    rw [map_mul, map_mul, map_mul, map_mul, ← i] at this
    exact mul_right_cancel₀ ((_root_.map_ne_zero _).2 (S.affine_derivative_ne_zero symmetric_shear_conjugation)) this
  refine ⟨fun b y => (c b).elim fun b' u => ((congrArg (ev y) (Subtype.ext ((h _).trans ((local_parameter_commutes_map b).trans
    (congrArg C u.2))))).trans ((ev y).commutes b')).trans u.1, fun j (f : S.R) u => ?_, fun (y y' : Fin a.n → S.F) u => ?_⟩
  · obtain ⟨x, -, -, u⟩ := coefficient_bound_of_algebraic_independence.1 u
    have e := (h f).trans ((congrArg _ u).trans (scaled_map_monomial _ _ _ _))
    exact coefficient_bound_of_algebraic_independence.2 ⟨_, _, integral_weight_coeff (Φ f) j, e.trans (congrArg _ ((congrArg (·.coeff j) e).trans (coeff_monomial_same _ _)).symm)⟩
  obtain rfl : y' = fun b => π (y b) := funext fun b => (S.e.comp C).injective ((u b).trans ((q _).trans
    (congrArg S.e ((scaled_map_monomial _ _ _ 0).trans (by simp)))))
  refine (S.compact_chart_density_gluing _).trans (Eq.trans ?_ ((congrArg _ (S.compact_chart_density_gluing y)).trans (q _)).symm)
  rw [scaled_map_monomial, weighted_determinant_map, mul_pow, map_pow, pow_one, mul_comm]
end paired_coordinate_locus_1

end finite_scale_index.integer_exponent_data.W
