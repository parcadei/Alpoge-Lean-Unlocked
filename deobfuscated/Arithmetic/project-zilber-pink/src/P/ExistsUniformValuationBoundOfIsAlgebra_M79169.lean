import P.WeightedIrreducibilityBounds_M75348

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.SelfAdjointLieProjection
open Filter PowerSeries Matrix
variable {R R' A A' W n : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A'] [AddCommGroup W] [Fintype n]
  [DecidableEq n] {m m' : ℕ}
attribute [local instance 10000] Ring.toIntAlgebra AddCommGroup.toIntModule

def exists_eventual_affine_exponent (I : Fin m → ℕ) : List (Fin m) := (List.finRange m).flatMap fun i => List.replicate (I i) i
theorem count_exponent_list (I : Fin m → ℕ) (j : Fin m) : (exists_eventual_affine_exponent I).count j = I j := by
  rw [exists_eventual_affine_exponent, List.count_flatMap, ← Fin.sum_univ_def]; simp [List.count_replicate]
def exists_uniform_valuation_bound_of_is_algebraic (D : Fin m → AddMonoid.End W) (I : Fin m → ℕ) : AddMonoid.End W := ((exists_eventual_affine_exponent I).map D).prod
variable {D : Fin m → AddMonoid.End W}
theorem span_power_zero_eq_one : exists_uniform_valuation_bound_of_is_algebraic D 0 = 1 := by
  rw [exists_uniform_valuation_bound_of_is_algebraic, show exists_eventual_affine_exponent 0 = [] from List.flatMap_eq_nil_iff.2 fun _ _ => rfl]; rfl
theorem matrix_pow_prod_add_single (h : ∀ i j, Commute (D i) (D j)) (I : Fin m → ℕ) (j : Fin m) : exists_uniform_valuation_bound_of_is_algebraic D (I + Pi.single j 1) = exists_uniform_valuation_bound_of_is_algebraic D I * D j := by
  rw [exists_uniform_valuation_bound_of_is_algebraic, ((List.perm_iff_count (l₂ := exists_eventual_affine_exponent I ++ [j])).2 fun i => by
    by_cases e : j = i <;> simp [count_exponent_list, e, List.count_singleton]).map D |>.prod_eq'
      (List.pairwise_map.2 (List.pairwise_of_forall h))]
  simp [exists_uniform_valuation_bound_of_is_algebraic]
namespace InseparableResidueComparison
variable (F : InseparableResidueComparison A) {F' : InseparableResidueComparison A'} (u : Fin m → A) (l : W →+ A) {δ : DualDerivationBasis A}
variable (D) in
def T : W →+ A where
  toFun w := F.S u fun I => l (exists_uniform_valuation_bound_of_is_algebraic D I w)
  map_zero' := by simp only [map_zero]; exact map_zero _
  map_add' v w := by simp only [map_add]; exact map_add (F.S u) _ _
def ConvexCoordinateChart (δ : DualDerivationBasis A) : Prop := δ F.π = 0 ∧ ∀ k, ∀ z ∈ F.J k, δ z ∈ F.J k
theorem bounded_complexity_of_uniform_implication : F.zero_free_polydisc_iff_ring_bifiltration.ConvexCoordinateChart deriv_coordinate_ratio := ⟨deriv_coordinate_constant _, F.coordinate_ratio_mem_ideal⟩
theorem constant_pair_mem_graph (a : A) : (C a, a) ∈ transfer_invariant_valuation_predicate constantCoeff := constantCoeff_C a
theorem eval_polynomial_substitution {z w : A⟦X⟧ × A} (h : z ∈ F.ev) (k : w ∈ F.ev) (e : z.1 - w.1 = 0) : z.2 = w.2 :=
  sub_eq_zero.1 (F.aeval_ad_mul_vec_eq_zero_descends (e ▸ (sub_mem h k : (z.1 - w.1, z.2 - w.2) ∈ _)))
theorem term_eq_zero_of_ge (w : W) : F.T D 0 l w = l w := (F.sum_zero_eq_constant _).trans (by rw [span_power_zero_eq_one]; rfl)
variable {F u l}
theorem transform_preserves_relation {Γ : Subring (A × A')} (c : F.SubspaceDivisorData F' Γ) {u' l'} (hu : ∀ i, (u i, u' i) ∈ Γ) (hl : ∀ w, (l w, l' w) ∈ Γ) (w : W) :
    (F.T D u l w, F'.T D u' l' w) ∈ Γ := c.S hu fun _ => hl _
theorem derivation_apply_linear_expansion (h : ∀ i j, Commute (D i) (D j)) (r : F.ConvexCoordinateChart δ) {α : Fin m → A} {ι : Type} [Fintype ι] {β : ι → A} {l' : ι → W →+ A}
    (e : ∀ w, δ (l w) = ∑ j, α j * l (D j w) - ∑ c, β c * l' c w) (w : W) :
    δ (F.T D u l w) = ∑ j, (α j + F.π * δ (u j)) * F.T D u l (D j w) - ∑ c, β c * F.T D u (l' c) w := by
  have c : ∀ I j, D j (exists_uniform_valuation_bound_of_is_algebraic D I w) = exists_uniform_valuation_bound_of_is_algebraic D I (D j w) := fun I j => DFunLike.congr_fun
    (Commute.list_prod_right _ _ (List.forall_mem_map.2 fun i _ => h j i)).eq w
  refine (F.derivation_series_expansion u _ δ r.1 r.2).trans ?_
  rw [show (fun I => δ (l (exists_uniform_valuation_bound_of_is_algebraic D I w))) = ∑ j, α j • (fun I => l (exists_uniform_valuation_bound_of_is_algebraic D I (D j w))) - ∑ c, β c • fun I => l' c (exists_uniform_valuation_bound_of_is_algebraic D I w) by
    ext I; simp [e, c]]
  simp only [map_sub, map_sum, map_smul, matrix_pow_prod_add_single h, add_mul, Finset.sum_add_distrib, smul_eq_mul]
  exact (sub_add_eq_add_sub _ _ _).trans rfl
def exists_combined_theta_data (u : Fin m → A) (i : Fin m) : A⟦X⟧ := C (u i) * X
theorem constant_coeff_invariant (i : Fin m) : (exists_combined_theta_data u i, (0 : Fin m → A) i) ∈ transfer_invariant_valuation_predicate constantCoeff := show constantCoeff (C (u i) * X) = 0 by simp
theorem rat_cast_single_one (i : Fin m) : (exists_combined_theta_data u i, u i) ∈ F.ev := by simpa [exists_combined_theta_data] using mul_mem (F.ev_const (u i)) F.ev_variable
theorem coordinate_ratio_eq_constant (i : Fin m) : deriv_coordinate_ratio (exists_combined_theta_data u i) = C (u i) := by rw [exists_combined_theta_data, deriv_coordinate_ratio.leibniz, deriv_coordinate_constant, derivative_variable]; simp
variable (F u l) in
theorem exists_generators_with_coordinate_ratios (h : ∀ i j, Commute (D i) (D j)) : ∃ L : W →+ A⟦X⟧, ∀ w, constantCoeff (L w) = l w ∧ (L w, F.T D u l w) ∈ F.ev ∧
    deriv_coordinate_ratio (L w) = ∑ j, C (F.π * u j) * L (D j w) := ⟨F.zero_free_polydisc_iff_ring_bifiltration.T D (exists_combined_theta_data u) (C.toAddMonoidHom.comp l), fun w =>
  ⟨Eq.trans (transform_preserves_relation F.analytic_matrix_lift_unique constant_coeff_invariant (l := C.toAddMonoidHom.comp l) (l' := l) (fun _ => constant_pair_mem_graph _) w) (F.term_eq_zero_of_ge l w), transform_preserves_relation F.exists_uniform_arithmetic_bound_1 rat_cast_single_one (fun _ => F.ev_const _) w,
    (derivation_apply_linear_expansion h F.bounded_complexity_of_uniform_implication (α := 0) (β := Empty.elim) (l' := Empty.elim) (fun _ => (deriv_coordinate_constant _).trans (by simp)) w).trans (by
      simp only [coordinate_ratio_eq_constant, map_mul, Pi.zero_apply, zero_add, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]; rfl)⟩⟩
end InseparableResidueComparison

structure PeriodGrowthBounds (R n : Type) [CommRing R] [Fintype n] (m : ℕ) where
  d : Fin m → DualDerivationBasis R
  B : Fin m → Matrix n n R
  adjoint_commutator_estimate : ∀ i j f, d i (d j f) = d j (d i f)
  is_algebraic_of_forall_valuation_subrings : ∀ i j, (B j).map (d i) + B j * B i = (B i).map (d j) + B i * B j
namespace PeriodGrowthBounds
open InseparableResidueComparison
variable (a : PeriodGrowthBounds R n m) (F : InseparableResidueComparison A) {F' : InseparableResidueComparison A'} (x : R →+* A) (u : Fin m → A) {δ : DualDerivationBasis A}
def differential_anticommutes_with_action (i : Fin m) : AddMonoid.End R := (a.d i).toLinearMap.toAddMonoidHom
@[simp] theorem coordinate_derivation_apply_2 (i : Fin m) (f : R) : a.differential_anticommutes_with_action i f = a.d i f := rfl
def o097893 (i : Fin m) : AddMonoid.End (n → R) := AddMonoidHom.mk' (fun v => a.d i ∘ v + v ᵥ* a.B i) fun v w => by
  ext; simp only [add_vecMul, Pi.add_apply, Function.comp_apply, map_add]; ring
theorem connection_apply (i : Fin m) (v : n → R) : a.o097893 i v = a.d i ∘ v + v ᵥ* a.B i := rfl
theorem exists_approx_of_decomposition_invariant (i j : Fin m) : Commute (a.differential_anticommutes_with_action i) (a.differential_anticommutes_with_action j) := AddMonoidHom.ext (a.adjoint_commutator_estimate i j)
theorem derivation_map_matrix_mul {k : Type} (δ : DualDerivationBasis A) (M : Matrix k n A) (N : Matrix n n A) : (M * N).map δ = M.map δ * N + M * N.map δ := by
  ext i j; simp [mul_apply, Finset.sum_add_distrib, add_comm, mul_comm]
theorem DirectSumDecomposition (i j : Fin m) : Commute (a.o097893 i) (a.o097893 j) := AddMonoidHom.ext fun v => funext fun c => by
  have e := fun i j => congrFun (congrFun (derivation_map_matrix_mul (a.d i) (of fun _ : Unit => v) (a.B j)) ()) c
  have := congrFun (congrArg (v ᵥ* ·) (a.is_algebraic_of_forall_valuation_subrings i j)) c
  change ∀ i j, a.d i ((v ᵥ* a.B j) c) = (a.d i ∘ v ᵥ* a.B j) c + (v ᵥ* (a.B j).map (a.d i)) c at e
  change a.d i (a.d j (v c) + _) + ((a.d j ∘ v + v ᵥ* a.B j) ᵥ* a.B i) c = a.d j (a.d i (v c) + _) + ((a.d i ∘ v + v ᵥ* a.B i) ᵥ* a.B j) c
  simp only [map_add, e, add_vecMul, vecMul_add, vecMul_vecMul, Pi.add_apply, a.adjoint_commutator_estimate i j] at this ⊢
  linear_combination this
theorem scalar_action_intertwining [Module R W] (h : ∀ i j, Commute (D i) (D j)) (z : ∀ i (f : R) w, D i (f • w) = a.d i f • w + f • D i w)
    {l : W →+ A} (e : ∀ (f : R) w, l (f • w) = x f * l w) (f : R) (w : W) :
    F.T D u l (f • w) = F.T a.differential_anticommutes_with_action u x f * F.T D u l w := by
  obtain ⟨L, hL⟩ := F.exists_generators_with_coordinate_ratios u l h
  obtain ⟨K, hK⟩ := F.exists_generators_with_coordinate_ratios u x a.exists_approx_of_decomposition_invariant
  refine F.eval_polynomial_substitution (hL _).2.1 (mul_mem (hK f).2.1 (hL w).2.1)
    (F.exists_bounded_local_ideal_expansion (g := fun p : R × W => L (p.1 • p.2) - K p.1 * L p.2) (fun p => ?_) (fun I t p => ?_) (f, w))
  · rw [map_sub, map_mul, (hL _).1, (hL _).1, (hK _).1, e]; exact sub_self _
  · convert sum_mem fun j (_ : j ∈ Finset.univ) => I.mul_mem_left (C (F.π * u j)) (add_mem (t (a.differential_anticommutes_with_action j p.1, p.2)) (t (p.1, D j p.2)))
    rw [map_sub, deriv_coordinate_ratio.leibniz, (hL _).2.2, (hL _).2.2, (hK _).2.2, smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [z, map_add, coordinate_derivation_apply_2]; ring
theorem tre_100 {f : R} {s : Finset (Fin m)} (h : ∀ i, a.d i f = if i ∈ s then 1 else 0) :
    F.T a.differential_anticommutes_with_action u x f = x f + ∑ i ∈ s, F.π * u i := by
  obtain ⟨K, hK⟩ := F.exists_generators_with_coordinate_ratios u x a.exists_approx_of_decomposition_invariant
  have k : ∀ (f : R) (c : A), deriv_coordinate_ratio (K f) = C c → K f - (C (x f) + C c * X) = 0 := fun f c e => F.exists_bounded_local_ideal_expansion (g := fun _ : Unit => _)
    (fun _ => by simp [(hK f).1]) (fun I _ _ => by
      rw [map_sub, map_add, e, deriv_coordinate_ratio.leibniz, deriv_coordinate_constant, deriv_coordinate_constant, derivative_variable]; simp) ()
  have o := k 1 0 (by simp [(hK _).2.2])
  rw [map_zero, zero_mul, add_zero, map_one x, map_one C, sub_eq_zero] at o
  exact (F.eval_polynomial_substitution (hK f).2.1 (add_mem (F.ev_const _) (mul_mem (F.ev_const _) F.ev_variable)) (k f (∑ i ∈ s, F.π * u i)
    (by simp [(hK _).2.2, h, apply_ite K, o]))).trans (congrArg (x f + ·) (mul_one _))
def lie_projection_bound_mono : R →+* A where
  __ := F.T a.differential_anticommutes_with_action u x
  map_one' := (a.tre_100 F x u (s := ∅) fun i => (a.d i).map_one_eq_zero).trans (by simp)
  map_mul' := a.scalar_action_intertwining F x u a.exists_approx_of_decomposition_invariant (fun i f w => ((a.d i).leibniz f w).trans ((add_comm _ _).trans (congrArg (· + _)
    (mul_comm _ _)))) (map_mul x)
def la (b : n) : (n → R) →+ A := (x : R →+ A).comp (Pi.evalAddMonoidHom _ b)
def Y : Matrix n n A := of fun c b => F.T a.o097893 u (la x b) (Pi.single c 1)
theorem projection_on_dual_coordinates {t : Fin m → R} (h : ∀ i j, a.d i (t j) = if i = j then 1 else 0) (j : Fin m) :
    a.lie_projection_bound_mono F x u (t j) = x (t j) + F.π * u j := (a.tre_100 F x u (s := {j}) fun i => by simp [h]).trans (by simp)
theorem projection_at_zero : a.lie_projection_bound_mono F x 0 = x := RingHom.ext (F.term_eq_zero_of_ge _)
theorem value_zero_eq_one : a.Y F x 0 = 1 := Matrix.ext fun c b => (F.term_eq_zero_of_ge _ _).trans (by
  by_cases e : c = b <;> simp [la, e, one_apply])
theorem lie_projection_composition_apply (v : n → R) (b : n) : F.T a.o097893 u (la x b) v = (a.lie_projection_bound_mono F x u ∘ v ᵥ* a.Y F x u) b := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  refine Finset.sum_congr rfl fun c _ => a.scalar_action_intertwining F x u a.DirectSumDecomposition (fun i f w => funext fun c => ?_) (fun f w => map_mul x _ _) _ _
  simp [connection_apply, smul_vecMul, mul_add, mul_comm, add_assoc, add_left_comm]
variable {F x u}
theorem subring_relation_lift {Γ : Subring (A × A')} (c : F.SubspaceDivisorData F' Γ) {u'} {x' : R →+* A'} (hu : ∀ i, (u i, u' i) ∈ Γ) (hx : ∀ f, (x f, x' f) ∈ Γ) :
    (∀ f, (a.lie_projection_bound_mono F x u f, a.lie_projection_bound_mono F' x' u' f) ∈ Γ) ∧ ∀ i j, (a.Y F x u i j, a.Y F' x' u' i j) ∈ Γ :=
  ⟨transform_preserves_relation c hu hx, fun _ _ => transform_preserves_relation c hu (fun _ => hx _) _⟩
theorem self_adjoint_lie_projection_map (f : A →+* A') (c : F.SubspaceDivisorData F' (transfer_invariant_valuation_predicate f)) :
    f.comp (a.lie_projection_bound_mono F x u) = a.lie_projection_bound_mono F' (f.comp x) (f ∘ u) ∧ (a.Y F x u).map f = a.Y F' (f.comp x) (f ∘ u) :=
  (a.subring_relation_lift c (x' := f.comp x) (u' := f ∘ u) (fun _ => rfl) fun _ => rfl).imp (fun h => RingHom.ext h) fun h => Matrix.ext h
theorem derivation_map_of_solution (r : F.ConvexCoordinateChart δ) {α : Fin m → A} (e : ∀ f, δ (x f) = ∑ j, α j * x (a.d j f)) :
    (∀ f, δ (a.lie_projection_bound_mono F x u f) = ∑ j, (α j + F.π * δ (u j)) * a.lie_projection_bound_mono F x u (a.d j f)) ∧ (a.Y F x u).map δ =
      (∑ j, (α j + F.π * δ (u j)) • (a.B j).map (a.lie_projection_bound_mono F x u)) * a.Y F x u - a.Y F x u * ∑ j, α j • (a.B j).map x := by
  refine ⟨fun f => (derivation_apply_linear_expansion a.exists_approx_of_decomposition_invariant r (β := Empty.elim) (l' := Empty.elim) (fun f => (e f).trans (by simp)) f).trans
    (sub_zero _), Matrix.ext fun c b => (derivation_apply_linear_expansion a.DirectSumDecomposition r (α := α) (β := fun c => (∑ j, α j • (a.B j).map x) c b) (l' := la x)
      (fun v => (e _).trans ?_) _).trans (congrArg₂ _ ?_ (Finset.sum_congr rfl fun _ _ => mul_comm _ _))⟩
  · simp only [Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    simp [la, connection_apply, vecMul, dotProduct, mul_add, Finset.mul_sum, mul_comm, mul_left_comm]
  · rw [Finset.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, lie_projection_composition_apply, show a.o097893 j (Pi.single c 1) = a.B j c by ext i; by_cases e : i = c <;> simp [connection_apply, e]]; rfl
theorem paired_matrix_mul_mem {Γ : Subring (A × A')} {M N : Matrix n n A} {M' N' : Matrix n n A'} (h : ∀ i j, (M i j, M' i j) ∈ Γ)
    (k : ∀ i j, (N i j, N' i j) ∈ Γ) (i j : n) : ((M * N) i j, (M' * N') i j) ∈ Γ := by
  rw [mul_apply, mul_apply, prod_mk_sum]; exact sum_mem fun c _ => mul_mem (h i c) (k c j)
theorem gen (b : PeriodGrowthBounds R' n m') (η : R' →+* R) (t : Fin m' → R) (h : ∀ i f, a.d i (η f) = ∑ k, a.d i (t k) * η (b.d k f))
    {Γ : Matrix n n R} (fl : ∀ i, Γ.map (a.d i) + Γ * a.B i = (∑ k, a.d i (t k) • (b.B k).map η) * Γ)
    {y : R' →+* A} {u₀ v : Fin m' → A} (e : b.lie_projection_bound_mono F y u₀ = x.comp η) (wed_100 : ∀ k, a.lie_projection_bound_mono F x u (t k) = x (t k) + F.π * v k)
    {M N : Matrix n n A} (s : b.Y F y u₀ * M = Γ.map x * N) : b.lie_projection_bound_mono F y (u₀ + v) = (a.lie_projection_bound_mono F x u).comp η ∧
      b.Y F y (u₀ + v) * M = Γ.map (a.lie_projection_bound_mono F x u) * (a.Y F x u * N) := by
  obtain ⟨ρ, r1, r2⟩ := F.lie_representation_of_adjoint_generation (m := m)
  have tendsto_inv_pow_at_top_zero : ρ 0 = 0 := F.reg _ ((r2 0).symm.trans (if_pos rfl))
  obtain ⟨V, hV⟩ : ∃ V : Fin m' → A⟦X⟧, ∀ k, F.zero_free_polydisc_iff_ring_bifiltration.evaluation_pair_mem_relation (projective_orbit_power_series r1) (exists_combined_theta_data u) (fun I => C (x (exists_uniform_valuation_bound_of_is_algebraic a.differential_anticommutes_with_action I (t k)))) = V k := ⟨_, fun _ => rfl⟩
  have tot_100 : F.SubspaceDivisorData F.zero_free_polydisc_iff_ring_bifiltration (transfer_invariant_valuation_predicate C) := subspace_divisor_of_map_uniformizer _ (fun k z n => by
    rw [zero_free_polydisc_iff_ring_bifiltration, RingHom.mem_ker, map_C, Ideal.Quotient.eq_zero_iff_mem.2 n, map_zero]) rfl
  have vanish_of_mul_vec_eq_zero : ∀ k, (C (u₀ k) + V k, u₀ k) ∈ transfer_invariant_valuation_predicate constantCoeff := fun k => by
    have := F.analytic_matrix_lift_unique.evaluation_pair_mem_relation (projective_orbit_power_series r1) r1 (fun _ => constant_pair_mem_graph _) (constant_coeff_invariant (u := u)) fun I => constant_pair_mem_graph (x (exists_uniform_valuation_bound_of_is_algebraic a.differential_anticommutes_with_action I (t k)))
    rw [hV, evaluation_pair_zero, tendsto_inv_pow_at_top_zero, zero_mul] at this
    simpa using add_mem (constant_pair_mem_graph (u₀ k)) this
  have half_support_integral : ∀ k, (C (u₀ k) + V k, (u₀ + v) k) ∈ F.ev := fun k => add_mem (F.ev_const _) (show (_, _) ∈ _ by
    convert F.exists_uniform_arithmetic_bound_1.evaluation_pair_mem_relation (projective_orbit_power_series r1) r1 (fun _ => F.ev_const _) (rat_cast_single_one (u := u)) fun I => F.ev_const (x (exists_uniform_valuation_bound_of_is_algebraic a.differential_anticommutes_with_action I (t k)))
    · exact (hV k).symm
    · refine sub_eq_zero.1 (F.reg _ ((mul_sub _ _ _).trans (sub_eq_zero.2 (add_left_cancel ((wed_100 k).symm.trans
        ((F.series_eq_constant_add_uniformizer_mul r1 u _ r2).trans ?_))))))
      rw [span_power_zero_eq_one]; rfl)
  obtain ⟨a1, a2⟩ := a.derivation_map_of_solution (u := exists_combined_theta_data u) (x := C.comp x) F.bounded_complexity_of_uniform_implication (α := 0) fun f => (deriv_coordinate_constant _).trans (by simp)
  obtain ⟨evr_100, blm_100⟩ := b.derivation_map_of_solution (u := fun k => C (u₀ k) + V k) (x := C.comp y) F.bounded_complexity_of_uniform_implication (α := 0) fun f => (deriv_coordinate_constant _).trans (by simp)
  obtain ⟨a3, le_one_sub_inv_mul⟩ := a.subring_relation_lift F.analytic_matrix_lift_unique (x := C.comp x) (x' := x) (constant_coeff_invariant (u := u)) fun _ => constant_pair_mem_graph _
  obtain ⟨def_100, par_102⟩ := b.subring_relation_lift F.analytic_matrix_lift_unique (x := C.comp y) (x' := y) vanish_of_mul_vec_eq_zero fun _ => constant_pair_mem_graph _
  obtain ⟨iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := a.subring_relation_lift F.exists_uniform_arithmetic_bound_1 (x := C.comp x) (x' := x) (rat_cast_single_one (u := u)) fun _ => F.ev_const _
  obtain ⟨auxiliary_height_bound, polynomial_matrix_data_1⟩ := b.subring_relation_lift F.exists_uniform_arithmetic_bound_1 (x := C.comp y) (x' := y) half_support_integral fun _ => F.ev_const _
  have paired_coordinate_map_2 : ∀ k, deriv_coordinate_ratio (a.lie_projection_bound_mono F.zero_free_polydisc_iff_ring_bifiltration (C.comp x) (exists_combined_theta_data u) (t k)) = F.zero_free_polydisc_iff_ring_bifiltration.π * deriv_coordinate_ratio (C (u₀ k) + V k) := fun k => by
    rw [show a.lie_projection_bound_mono F.zero_free_polydisc_iff_ring_bifiltration (C.comp x) (exists_combined_theta_data u) (t k) = C _ + C F.π * V k from hV k ▸ F.zero_free_polydisc_iff_ring_bifiltration.series_eq_constant_add_uniformizer_mul (projective_orbit_power_series r1) _ _ fun I => by
      rw [show F.zero_free_polydisc_iff_ring_bifiltration.co I = C (F.co I) from ((map_prod C _ _).trans (Finset.prod_congr rfl fun _ _ => tot_100.dp _)).symm,
        ← map_zero C, ← apply_ite C, r2, map_mul]; rfl, map_add, map_add, deriv_coordinate_ratio.leibniz, deriv_coordinate_constant, deriv_coordinate_constant, deriv_coordinate_constant, smul_zero, add_zero,
      zero_add, zero_add]; rfl
  rw [projection_at_zero] at a3
  rw [value_zero_eq_one] at le_one_sub_inv_mul
  rw [e] at def_100
  simp only [Pi.zero_apply, zero_add, zero_smul, Finset.sum_const_zero, mul_zero, sub_zero, ← paired_coordinate_map_2] at a1 a2 evr_100 blm_100
  generalize a.lie_projection_bound_mono F.zero_free_polydisc_iff_ring_bifiltration (C.comp x) (exists_combined_theta_data u) = τ at *
  generalize b.lie_projection_bound_mono F.zero_free_polydisc_iff_ring_bifiltration (C.comp y) _ = τ' at *
  obtain rfl : τ' = τ.comp η := RingHom.ext fun f => sub_eq_zero.1 (F.exists_bounded_local_ideal_expansion (g := fun f => τ' f - τ (η f))
    (fun f => (map_sub _ _ _).trans (sub_eq_zero.2 ((def_100 f).trans (a3 _).symm))) (fun I s f => by
      convert sum_mem fun k (_ : k ∈ Finset.univ) => I.mul_mem_left (deriv_coordinate_ratio (τ (t k))) (s (b.d k f))
      simp only [map_sub, evr_100, mul_sub, Finset.sum_sub_distrib, a1, h, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm (f := fun j k => _ * (_ * (_ * τ (η (b.d k f)))))]) f)
  refine ⟨RingHom.ext fun f => F.eval_polynomial_substitution (auxiliary_height_bound f) (iterate_two_pow_le_ack (η f)) (sub_self _), ?_⟩
  generalize a.Y F.zero_free_polydisc_iff_ring_bifiltration (C.comp x) (exists_combined_theta_data u) = P at *
  generalize b.Y F.zero_free_polydisc_iff_ring_bifiltration (C.comp y) _ = Q at *
  have c0 : ∀ M : Matrix n n A, (M.map C).map deriv_coordinate_ratio = 0 := fun M => Matrix.ext fun _ _ => deriv_coordinate_constant _
  have g : (Γ.map τ).map deriv_coordinate_ratio + Γ.map τ * ∑ j, (F.zero_free_polydisc_iff_ring_bifiltration.π * deriv_coordinate_ratio (exists_combined_theta_data u j)) • (a.B j).map τ =
      (∑ k, deriv_coordinate_ratio (τ (t k)) • (b.B k).map (τ.comp η)) * Γ.map τ := by
    rw [show (Γ.map τ).map deriv_coordinate_ratio = ∑ j, (F.zero_free_polydisc_iff_ring_bifiltration.π * deriv_coordinate_ratio (exists_combined_theta_data u j)) • (Γ.map (a.d j)).map τ by
      ext i j : 2; simp [a1, Matrix.sum_apply], Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [mul_smul_comm, ← smul_add, ← Matrix.map_mul, ← Matrix.map_add _ (map_add τ), fl, a1, Finset.sum_smul]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.map_mul, ← smul_mul_assoc]
    congr 1; ext i j : 2; simp [Matrix.sum_apply, Finset.mul_sum, mul_assoc]
  have z : (Q * M.map C - Γ.map τ * (P * N.map C)).map deriv_coordinate_ratio =
      (∑ k, deriv_coordinate_ratio (τ (t k)) • (b.B k).map (τ.comp η)) * (Q * M.map C - Γ.map τ * (P * N.map C)) := by
    rw [Matrix.map_sub _ (map_sub (deriv_coordinate_ratio (A := A))), derivation_map_matrix_mul, derivation_map_matrix_mul, derivation_map_matrix_mul, c0, c0, a2, blm_100, mul_sub, ← mul_assoc _ (Γ.map τ), ← g]
    simp only [mul_zero, add_zero, add_mul, mul_assoc]
  refine Matrix.ext fun i j => F.eval_polynomial_substitution (paired_matrix_mul_mem polynomial_matrix_data_1 (N := M.map C) (fun _ _ => F.ev_const _) i j) (paired_matrix_mul_mem (M := Γ.map τ)
    (fun _ _ => iterate_two_pow_le_ack _) (paired_matrix_mul_mem iterate_ack_le_higher_ack (N := N.map C) fun _ _ => F.ev_const _) i j)
      (F.exists_bounded_local_ideal_expansion (g := fun i => (Q * M.map C - Γ.map τ * (P * N.map C)) i j) (fun i => ?_) (fun I s i => ?_) i)
  · refine Eq.trans (sub_mem (paired_matrix_mul_mem par_102 (N := M.map C) (N' := M) (fun _ _ => constant_pair_mem_graph _) i j) (paired_matrix_mul_mem (M := Γ.map τ)
      (M' := Γ.map x) (fun _ _ => a3 _) (paired_matrix_mul_mem le_one_sub_inv_mul (N := N.map C) (N' := N) fun _ _ => constant_pair_mem_graph _) i j)) ?_
    rw [s, one_mul]; exact sub_self _
  · exact (congrArg (· ∈ I) (congrFun (congrFun z i) j)).mpr (sum_mem fun c _ => I.mul_mem_left _ (s c))
theorem automorphy_factor_action {t : Fin m → R} (h : ∀ i j, a.d i (t j) = if i = j then 1 else 0) (v : Fin m → A) :
    a.lie_projection_bound_mono F x (u + v) = a.lie_projection_bound_mono F (a.lie_projection_bound_mono F x u) v ∧ a.Y F x (u + v) = a.Y F (a.lie_projection_bound_mono F x u) v * a.Y F x u := by
  simpa using a.gen a (.id R) t (by simp [h]) (Γ := 1) (fun i => by
    rw [show (1 : Matrix n n R).map (a.d i) = 0 by ext c e; by_cases l : c = e <;> simp [l]]; simp [h]) rfl
    (a.projection_on_dual_coordinates F _ v h) (M := 1) (N := a.Y F x u) (by simp)
theorem linear_differential_operator_identity (b : PeriodGrowthBounds R' n m') (η : R' →+* R) (t : Fin m' → R) (h : ∀ i f, a.d i (η f) = ∑ k, a.d i (t k) * η (b.d k f))
    {Γ : Matrix n n R} (fl : ∀ i, Γ.map (a.d i) + Γ * a.B i = (∑ k, a.d i (t k) • (b.B k).map η) * Γ) {v : Fin m' → A}
    (wed_100 : ∀ k, a.lie_projection_bound_mono F x u (t k) = x (t k) + F.π * v k) : b.lie_projection_bound_mono F (x.comp η) v = (a.lie_projection_bound_mono F x u).comp η ∧
      b.Y F (x.comp η) v * Γ.map x = Γ.map (a.lie_projection_bound_mono F x u) * a.Y F x u := by
  simpa only [zero_add, mul_one] using a.gen b η t h fl (b.projection_at_zero F _) wed_100 (M := Γ.map x) (N := 1) (by simp [value_zero_eq_one])
end PeriodGrowthBounds

end finite_scale_index.SelfAdjointLieProjection
