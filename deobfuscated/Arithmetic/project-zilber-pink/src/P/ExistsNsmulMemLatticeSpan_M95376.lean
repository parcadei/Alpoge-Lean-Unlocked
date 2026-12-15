import P.FrameReciprocalIdentity_M36477

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.differential_field_condition_11
open Matrix finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField IsLocalRing Filter Topology
open valuation_matrix_subring (cocharacter_continuation_condition)
theorem eq_zero_of_forall_pow_dvd {p : ℕ} {A : Type} [CommRing A] (c : FilteredCoefficientConditions p A) {r : A} (h : ∀ n : ℕ, (p : A) ^ n ∣ r) : r = 0 :=
  IsHausdorff.haus c.toIsHausdorff r fun n => by
    simpa [SModEq.zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using h n
theorem inp_100 (bounded_polynomial_projection : polynomial_method_hypothesis) {p : ℕ} [Fact p.Prime] (v : PadicComplexValuation p) (V : FilteredCoefficientConditions p v.V) {A : Type} [CommRing A] (c : FilteredCoefficientConditions p A) {z : ℂ}
    (a : IsAlgebraic ℚ z) (k : z ∈ complex_valuation_subring v) : ∃ (m : ℕ) (r : A), ∀ x : A →+* v.V, (x r : ℂ) = p ^ m * z := by
  have hp : p.Prime := Fact.out
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨m, o⟩ : ∃ m : ℕ, (p : ℂ) ^ m * z ∈ v.V := by
    obtain ⟨n, n0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 a).exists_integral_multiple
    obtain ⟨w, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := v.V) i.tower_top
    obtain ⟨m, n', c, rfl⟩ := WfDvdMonoid.max_power_factor n0 (Nat.prime_iff_prime_int.1 hp).irreducible
    obtain ⟨s, t, q⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 c
    obtain ⟨u, u1⟩ := ((residue_ne_zero_iff_isUnit (n' : v.V)).1 fun y => by
      simpa [prime_cast_residue_eq_zero, y, -map_intCast, -map_natCast] using congrArg (fun t : ℤ => residue v.V t) q).exists_right_inv
    have mem_subfield_of_algebraic_sequence : (n' : ℂ) * u = 1 := congrArg Subtype.val u1
    rw [zsmul_eq_mul] at e
    push_cast at e
    exact ⟨m, (by linear_combination (u : ℂ) * e + (p ^ m * z) * mem_subfield_of_algebraic_sequence : algebraMap v.V ℂ w * u = p ^ m * z) ▸ (w * u).2⟩
  have st : ∀ n : ℕ, ∃ t : ℤ, ((p : ℂ) ^ m * z - t) / p ^ n ∈ v.V := fun n => by
    induction n with
    | zero => exact ⟨0, by simpa using o⟩
    | succ n ih =>
      obtain ⟨t, w⟩ := ih
      obtain ⟨t', w'⟩ := (bounded_polynomial_projection p v.V hp v.lt).1 _ w (mem_algebraicClosure_iff.1 (div_mem (sub_mem (mul_mem (pow_mem (natCast_mem _ p) m)
        (mem_algebraicClosure_iff.2 a)) (intCast_mem _ t)) (pow_mem (natCast_mem _ p) n))) fun σ u => by
          simp [show σ z = z from Subring.mem_iInf.1 (Subring.mem_iInf.1 k σ) u]
      exact ⟨t + p ^ n * t', by convert w' using 1; push_cast; field_simp; ring⟩
  choose t ht using st
  have d : ∀ n, (p : v.V) ^ n ∣ ⟨_, o⟩ - t n := fun n => ⟨⟨_, ht n⟩, Subtype.ext (mul_div_cancel₀ _ (pow_ne_zero n p0)).symm⟩
  have derivation_eq_on_transcendence_basis : ∀ (n : ℕ) (b : ℤ), (p : v.V) ^ n ∣ b → (p : ℤ) ^ n ∣ b := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rintro b ⟨w, e⟩
      obtain ⟨b, rfl⟩ := ih b ⟨_, e.trans (by rw [pow_succ, mul_assoc])⟩
      rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, pow_succ, mul_assoc] at e
      refine pow_succ (p : ℤ) n ▸ mul_dvd_mul_left _ (by_contra fun y => ?_)
      obtain ⟨s, t, q⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 y
      simpa [prime_cast_residue_eq_zero, mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.2 hp.ne_zero)) e, -map_intCast, -map_natCast] using
        congrArg (fun t : ℤ => residue v.V t) q
  obtain ⟨r, hr⟩ := IsPrecomplete.prec c.toIsPrecomplete (f := fun n => (t n : A)) fun {i j} l => by
    simpa [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using map_dvd (Int.castRingHom A)
      (derivation_eq_on_transcendence_basis i (t i - t j) (by simpa using dvd_sub ((pow_dvd_pow _ l).trans (d j)) (d i)))
  refine ⟨m, r, fun x => congrArg Subtype.val (sub_eq_zero.1 (eq_zero_of_forall_pow_dvd V (r := ⟨_, o⟩ - x r) fun n => ?_)).symm⟩
  have : (p : A) ^ n ∣ t n - r := by simpa [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hr n
  simpa using dvd_add (d n) (by simpa using map_dvd x this : (p : v.V) ^ n ∣ t n - x r)

theorem exists_nsmul_mem_lattice_span (cl : modular_matrix_condition_9) (bounded_polynomial_projection : polynomial_method_hypothesis) (exists_ring_maps_with_nilpotent_images : smooth_continuity_condition_3) : paired_representation_bounds_empty := by
  intro D C s K W l H N A p _ v V M R _ δ a ι h
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have s1 : ∀ r, ¬ (p : a.R) ∣ r → ∃ x y E, a.power_series_evaluation_condition x y E ∧ IsUnit (x r) := fun r n => by
    obtain ⟨r₀, w, o⟩ := h.cp.2.2.1 r
    obtain ⟨x, y, t, u⟩ := (exists_ring_maps_with_nilpotent_images D C s K W l H N A p v V M R δ).2.2.2 R (.id R) δ.transfer_invariant_valuation_predicate r₀ fun ⟨w', e⟩ =>
      n ⟨w + ι w', by rw [mul_add, ← o, e, map_mul, map_natCast, sub_add_cancel]⟩
    obtain ⟨x, rfl, -⟩ := ((cl p _ _ _ Fact.out δ.transfer_invariant_valuation_predicate).2 _ ι h.cp).2.2.2.2.1 _ x V.pr.2.2.1
    refine ⟨x, y, _, (h.on _ _ _).2 ⟨t, rfl⟩, (residue_ne_zero_iff_isUnit _).1 ?_⟩
    rw [eq_add_of_sub_eq o, map_add, map_add, map_mul, map_mul, map_natCast x, prime_cast_residue_eq_zero, zero_mul, zero_add]
    exact (residue_ne_zero_iff_isUnit _).2 u
  have s2 : ∀ r, (∀ x y E, a.power_series_evaluation_condition x y E → x r = 0) → r = 0 := fun r z => eq_zero_of_forall_pow_dvd a.tendsto_of_completion_fixed fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨r, rfl⟩ := ih
      refine pow_succ (p : a.R) n ▸ mul_dvd_mul_left _ (by_contra fun y => ?_)
      obtain ⟨x, y, E, o, u⟩ := s1 r y
      simpa [u.ne_zero, (Fact.out : p.Prime).ne_zero] using z x y E o
  have pt : ∀ x y E, a.power_series_evaluation_condition x y E → W.WittCoordinateLift y (valuation_nat_eq_one_of_comap_eq v ((x.comp ι).comp δ.φ)) := fun x y E o => ((h.on _ _ _).1 o).1.exists_residue_specialization δ.mul_mem_both.le
  refine ⟨s1, s2, fun f₀ e => ?_, ?_⟩
  · have c : SmoothCoordinateFrame a (W.i δ.j) fun l => ι (δ.φ (f₀ l)) := fun x y E o => have t := pt x y E o
      ⟨A.exi_103 t, fun l => (t _).lift_unique_of_jacobian (e l ▸ A.integral_matrix_of_theta_ratio t.pow_mul_mem_of_span_mul_le (A.exi_103 t).2.1 l)⟩
    refine ⟨c, fun i f c' l => sub_eq_zero.1 (s2 _ fun x y E o => Subtype.ext ?_)⟩
    have := (c' x y E o).1.2.1
    rw [map_sub, map_mul]
    change (x (f l) : ℂ) * x _ - x _ = 0
    rw [(c' x y E o).2, (c x y E o).2, (c x y E o).2]
    field_simp
    ring
  let CanonicalAnticommutationRelations := fun (b : W.F) (r : Localization.Away (p : a.R)) => ∀ x y E (z : Localization.Away (p : a.R) →+* ℂ), a.power_series_evaluation_condition x y E →
    z.comp (algebraMap _ _) = valuation_nat_eq_one_of_comap_eq v x → W.IntegralMatrixHypotheses y b (z r)
  have un : ∀ {b r r'}, CanonicalAnticommutationRelations b r → CanonicalAnticommutationRelations b r' → r = r' := fun {b r r'} q q' => by
    obtain ⟨n, w, e⟩ := IsLocalization.Away.surj (p : a.R) (r - r')
    rw [s2 w fun x y E o => Subtype.ext (by
      have u := IsLocalization.Away.lift_comp (S := Localization.Away (p : a.R)) (p : a.R) (g := valuation_nat_eq_one_of_comap_eq v x) (by simpa using p0)
      refine (DFunLike.congr_fun u w).symm.trans ?_
      rw [RingHom.comp_apply, ← e, map_mul, map_sub, (q x y E _ o u).lift_unique_of_jacobian (q' x y E _ o u), sub_self, zero_mul]
      rfl), map_zero] at e
    exact sub_eq_zero.1 (((IsLocalization.Away.algebraMap_isUnit (p : a.R)).pow n).mul_left_eq_zero.1 e)
  have r1 : CanonicalAnticommutationRelations 1 1 := fun x y E z o _ => (map_one z).symm ▸ valuation_degree_bound_aux (pt x y E o).pow_mul_mem_of_span_mul_le
  have tendsto_inv_pow_at_top_zero : CanonicalAnticommutationRelations 0 0 := fun x y E z o _ => (map_zero z).symm ▸ finite_place_approximation (pt x y E o).pow_mul_mem_of_span_mul_le
  have matrix_map_mul_1 : ∀ {b b' r r'}, CanonicalAnticommutationRelations b r → CanonicalAnticommutationRelations b' r' → CanonicalAnticommutationRelations (b * b') (r * r') := fun q q' x y E z o u =>
    (map_mul z _ _).symm ▸ (q x y E z o u).mul (q' x y E z o u)
  have bounded_relation_complexity_of_section_coordinate : ∀ {b b' r r'}, CanonicalAnticommutationRelations b r → CanonicalAnticommutationRelations b' r' → CanonicalAnticommutationRelations (b + b') (r + r') := fun q q' x y E z o u =>
    (map_add z _ _).symm ▸ (q x y E z o u).add (q' x y E z o u)
  have derivation_residue_set : ∀ b : W.S δ.j, CanonicalAnticommutationRelations b (algebraMap a.R _ (ι (δ.φ b))) := fun b x y E z o u =>
    (congrArg (W.IntegralMatrixHypotheses y b) (DFunLike.congr_fun u _)).mpr (pt x y E o b)
  choose κ hκ using show W.S δ.j ⊔ algebraic_relation_of_cofinite_specializations W.F (complex_valuation_subring v) ≤
    { carrier := {b | ∃ r, CanonicalAnticommutationRelations b r}
      one_mem' := ⟨_, r1⟩
      zero_mem' := ⟨_, tendsto_inv_pow_at_top_zero⟩
      neg_mem' := fun ⟨r, q⟩ => ⟨-r, fun x y E z o u => (map_neg z _).symm ▸ (q x y E z o u).exi_106⟩
      mul_mem' := fun ⟨_, q⟩ ⟨_, q'⟩ => ⟨_, matrix_map_mul_1 q q'⟩
      add_mem' := fun ⟨_, q⟩ ⟨_, q'⟩ => ⟨_, bounded_relation_complexity_of_section_coordinate q q'⟩ } from sup_le (fun b u => ⟨_, derivation_residue_set ⟨b, u⟩⟩) (weighted_sum_bound_1 fun c u => by
    obtain ⟨m, r, e⟩ := inp_100 bounded_polynomial_projection v V.pr.2.2.1 a.tendsto_of_completion_fixed (mem_algebraicClosure_iff.1 c.2) u
    obtain ⟨w, e'⟩ := ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : a.R)) (p : a.R)).pow m).exists_right_inv
    refine ⟨algebraMap a.R _ r * w, fun x y E z o q => (congrArg (W.IntegralMatrixHypotheses y _) ?_).mpr (A.eval_rational_period_map (pt x y E o).pow_mul_mem_of_span_mul_le c)⟩
    have := congrArg z e'
    rw [map_mul, map_pow, map_natCast, map_natCast, map_one] at this
    rw [map_mul, show z (algebraMap a.R _ r) = _ from (DFunLike.congr_fun q r).trans (e x), mul_right_comm, this, one_mul])
  exact ⟨⟨⟨⟨fun b => κ b.2, un (hκ _) r1⟩, fun b b' => un (hκ _) (matrix_map_mul_1 (hκ b.2) (hκ b'.2))⟩, un (hκ _) tendsto_inv_pow_at_top_zero,
    fun b b' => un (hκ _) (bounded_relation_complexity_of_section_coordinate (hκ b.2) (hκ b'.2))⟩, RingHom.ext fun b => un (hκ _) (derivation_residue_set b), fun x y E z o u b => hκ b.2 x y E z o u⟩

theorem curve_point_bound_of_auxiliary_bounds (de : coordinate_ratio_analyticity_and_matrix_ode) (specialize_integer_variables : specialization_differential_valuation) (cl : modular_matrix_condition_9) (im : valuation_differential_condition_2) (co : cocharacter_continuation_condition) (uniform_bound_self_adjoint_integral_matrix : paired_representation_bounds_empty) : curve_point_bound_3 := by
  classical
  rintro D C s K W l H N A p _ v V 𝒢 - M a ⟨R, _, δ, ι, h⟩
  obtain ⟨d, a₀, b⟩ := exists_valuation_adapted_coordinates δ de co A
  have inj := ((cl p _ _ _ Fact.out δ.transfer_invariant_valuation_predicate).2 _ ι h.cp).1
  refine ⟨_, _, ((uniform_bound_self_adjoint_integral_matrix D C s K W l H N A p v V M R δ a ι h).2.2.1 (fun l => ⟨_, A.indexed_value_mem l⟩) fun _ => rfl).1, ⟨ι.range, fun _ => ⟨_, rfl⟩,
    fun j => ⟨⟨_, (h.t j).1.symm⟩, fun c => ⟨_, (congrFun (b.is_unit_of_invertible_change h j).1 c).symm⟩⟩, fun r => (h.cp.2.2.1 r).elim fun r₀ u =>
      ⟨_, ⟨r₀, rfl⟩, u⟩, fun x y E w o ar wei_121 => ?_⟩, fun g u => ?_⟩
  · obtain ⟨t, rfl⟩ := (h.on _ _ _).1 o
    obtain ⟨ε, e⟩ := A.analytic_at_orbit_coordinates δ.j y _ w (t.exists_residue_specialization δ.mul_mem_both.le) ar wei_121
    obtain ⟨ξ, x0, e'⟩ := im _ _ δ.φ ε (valuation_nat_eq_one_of_comap_eq v (x.comp ι)) (ModularDivisibilityData.exists_unique_adic_variable_lift specialize_integer_variables A δ).1 ((t.exists_residue_specialization δ.mul_mem_both.le).lift_unique_of_jacobian (wei_121 ▸ e.self_of_nhds.1))
      (e.mono fun _ q => q.2.1)
    have k : ∀ z r, Function.extend ι (ξ z) (valuation_nat_eq_one_of_comap_eq v x) (ι r) = ξ z r := fun z => inj.extend_apply _ _
    refine ⟨fun z => Function.extend ι (ξ z) (valuation_nat_eq_one_of_comap_eq v x), fun z => δ.g.map (ξ z) * W.E δ.j (w z), fun r => ?_, by
      beta_reduce; rw [x0, wei_121], ?_⟩
    · by_cases m : ∃ r₀, ι r₀ = r
      · obtain ⟨r₀, rfl⟩ := m
        exact (k 0 r₀).trans (DFunLike.congr_fun x0 r₀)
      · exact Function.extend_apply' _ _ _ m
    filter_upwards [e, e', e'.eventually_nhds] with z ⟨t₁, _, t₂⟩ ⟨q, transfer_definable_iff_from_distinguished_model⟩ q'
    obtain ⟨c1, c2⟩ := b.ch (ξ z) (.mk' (fun r => deriv (ξ · r) z) fun r r' => by
      simp only [map_add]; exact deriv_add (transfer_definable_iff_from_distinguished_model r) (transfer_definable_iff_from_distinguished_model r')) fun r r' => by
      simp only [AddMonoidHom.mk'_apply, map_mul]; exact (deriv_mul (transfer_definable_iff_from_distinguished_model r) (transfer_definable_iff_from_distinguished_model r')).trans (add_comm _ _)
    simp only [AddMonoidHom.mk'_apply] at c1 c2
    simp only [fun j => (h.t j).1, fun j => (b.is_unit_of_invertible_change h j).1, Function.comp_apply, k]
    refine ⟨((A.fr δ.j _ _ t₁).2.1 _ (q ▸ ordered_family_iso_map _ δ.iso)).1, fun j => (DFunLike.congr_fun q _).trans ((t₁ _).lift_unique_of_jacobian
      (A.integral_matrix_of_theta_ratio t₁.pow_mul_mem_of_span_mul_le (A.theta_coordinate_ne_zero t₁.pow_mul_mem_of_span_mul_le t₁.le) j)), ?_, fun i j => ?_⟩
    · rintro _ ⟨r, rfl⟩
      simp only [fun j => (b.is_unit_of_invertible_change h j).2, k]
      refine ⟨fun j => ⟨_, rfl⟩, c1 r ▸ (transfer_definable_iff_from_distinguished_model r).hasDerivAt, ?_⟩
      rintro _ ⟨r', rfl⟩
      simp only [← map_add, ← map_mul, k, and_self]
    · have de : ∀ r, deriv (ε · r) z = deriv (ξ · (δ.φ r)) z := fun r =>
        Filter.EventuallyEq.deriv_eq (q'.mono fun _ u => (DFunLike.congr_fun u.1 r).symm)
      simp only [de, ← q] at t₂
      rw [← Matrix.mul_assoc]
      have curve_point_vanishing_of_fiber_hypotheses := congrArg (· * W.E δ.j (w z)) c2
      beta_reduce at curve_point_vanishing_of_fiber_hypotheses
      rw [Matrix.add_mul, Matrix.mul_assoc] at curve_point_vanishing_of_fiber_hypotheses
      exact (HasDerivAt.fun_sum (u := Finset.univ) fun n _ => (transfer_definable_iff_from_distinguished_model (δ.g i n)).hasDerivAt.mul (t₂ n j)).congr_deriv
        (Finset.sum_add_distrib.trans (congrFun₂ curve_point_vanishing_of_fiber_hypotheses i j))
  · obtain ⟨n, c, f, e⟩ := V.norm_bound_high_imaginary M δ.j g δ.mul_mem_both.exists_finite_valuation_neighborhood.1 δ.eventually_distance_bound_of_rationality u
    let T : Subring W.F :=
      { carrier := {b | ∃ (J : Type) (_ : Fintype J) (c : J → v.V) (r : J → a.R), ∀ x y E, a.power_series_evaluation_condition x y E →
          W.IntegralMatrixHypotheses y b (∑ i, c i * x (r i) : v.V)}
        one_mem' := ⟨Unit, inferInstance, 1, 1, fun x y E o => by simpa using valuation_degree_bound_aux ((h.on _ _ _).1 o).1.pow_mul_mem_of_span_mul_le⟩
        zero_mem' := ⟨Unit, inferInstance, 0, 0, fun x y E o => by simpa using finite_place_approximation ((h.on _ _ _).1 o).1.pow_mul_mem_of_span_mul_le⟩
        neg_mem' := fun ⟨J, _, c, r, q⟩ => ⟨J, inferInstance, -c, r, fun x y E o => by simpa using (q x y E o).exi_106⟩
        mul_mem' := fun ⟨J, _, c, r, q⟩ ⟨J', _, c', r', q'⟩ => ⟨J × J', inferInstance, fun i => c i.1 * c' i.2, fun i => r i.1 * r' i.2,
          fun x y E o => by
            simp only [map_mul, mul_mul_mul_comm (c _) (c' _), Fintype.sum_prod_type, ← Finset.sum_mul_sum]
            exact (q x y E o).mul (q' x y E o)⟩
        add_mem' := fun ⟨J, _, c, r, q⟩ ⟨J', _, c', r', q'⟩ => ⟨J ⊕ J', inferInstance, Sum.elim c c', Sum.elim r r', fun x y E o => by
          rw [Fintype.sum_sum_type]; exact (q x y E o).add (q' x y E o)⟩ }
    have l1 : δ.S ≤ T := fun b m => ⟨Unit, inferInstance, 1, fun _ => ι (δ.lam ⟨b, m⟩), fun x y E o => by
      simpa using ((h.on _ _ _).1 o).1 ⟨b, m⟩⟩
    choose J _ c' r q using sup_le (δ.mul_mem_both.le.trans l1) (δ.mul_mem_both.full.trans (sup_le l1 (weighted_sum_bound_1 fun c m => ⟨Unit, inferInstance,
      fun _ => ⟨_, m⟩, 1, fun x y E o => by simpa using A.eval_rational_period_map ((h.on _ _ _).1 o).1.pow_mul_mem_of_span_mul_le c⟩)))
    let k := (Fintype.equivFin (Σ i, J (f i).2)).symm
    refine ⟨_, fun i => c (k i).1 * c' _ (k i).2, fun i => r _ (k i).2, fun x y E o => ?_⟩
    have t := specialize_of_kernel_inclusion ((h.on _ _ _).1 o).1.pow_mul_mem_of_span_mul_le fun b m => (q m x y E o).pow_mul_mem_of_span_mul_le
    rw [e y _ t, k.sum_comp fun i => c i.1 * c' _ i.2 * x (r _ i.2), Fintype.sum_sigma]
    simp only [mul_assoc, ← Finset.mul_sum, fun i => (t (f i)).lift_unique_of_jacobian (q (f i).2 x y E o)]
    exact (map_sum v.V.subtype (fun i => c i * ∑ j, c' (f i).2 j * x (r (f i).2 j)) _).symm

end finite_scale_index.extended_lie_algebra.differential_field_condition_11
