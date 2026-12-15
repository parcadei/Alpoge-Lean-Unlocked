import P.DifferentialHeightData_M86513
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.binary_lie_comparison_property
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R] {Λ : IntegralLieBracketBasis l} {A : Subring R} {Ψ h_loc_7724 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : transform_compatible n R}

variable (H R) in
structure SeparatedWeightBounds : Prop extends PairedRepresentationBounds H R where
  exists_uniformization_lattice : Std H
  homogeneous_triple_comparison : ∀ i j, H.wt i ≠ 0 → H.wt i + H.wt j = 0 → ∃ m ν, InvariantPolynomialCorrespondence H i j m ν ∧ IsUnit (m : R)
  sep : ∀ a b k, H.wt a k - H.wt b k ≠ 0 → IsUnit ((H.wt a k - H.wt b k : ℤ) : R)
  str : ∀ i a b, H.L.c i a b ≠ 0 → IsUnit ((H.L.c i a b : ℤ) : R)
theorem auxiliary_family_mono (σ : Std H) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → SeparatedWeightBounds H R := by
  choose m ν hc using fun p : {p : Fin n × Fin n // H.wt p.1 ≠ 0 ∧ H.wt p.1 + H.wt p.2 = 0} => σ.homogeneous_triple_comparison p.2.1 p.2.2
  obtain ⟨c1, h1⟩ := Finite.exists_le fun p => (m p).natAbs
  obtain ⟨c2, h2⟩ := Finite.exists_le fun p : Fin n × Fin n × Fin l => (H.wt p.1 p.2.2 - H.wt p.2.1 p.2.2).natAbs
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, h3⟩ := Finite.exists_le fun p : Fin n × Fin n × Fin n => (H.L.c p.1 p.2.1 p.2.2).natAbs
  exact ⟨(finite_scale_index.scaled_mul_mem_filtration H.L ℤ).det.natAbs + 3 + c1 + c2 + curve_point_vanishing_of_fiber_hypotheses, fun c hk R _ h => ⟨σ.g_of_lefschetz_and_symmetric_operators (by omega) h, σ,
    fun i j a b => ⟨_, _, hc ⟨(i, j), a, b⟩, abs_val_eq_one_of_valuation_eq_one h (hc _).ne ((h1 _).trans (by omega))⟩,
    fun a b k e => abs_val_eq_one_of_valuation_eq_one h e ((h2 (a, b, k)).trans (by omega)), fun i a b e => abs_val_eq_one_of_valuation_eq_one h e ((h3 (i, a, b)).trans (by omega))⟩⟩
theorem SeparatedWeightBounds.map (γ : SeparatedWeightBounds H R) {R' : Type} [CommRing R'] (φ : R →+* R') : SeparatedWeightBounds H R' := by
  have k : ∀ {z : ℤ}, IsUnit (z : R) → IsUnit (z : R') := fun h => by simpa using h.map φ
  refine ⟨⟨map_ofNat φ 2 ▸ γ.two.map φ, map_ofNat φ 3 ▸ γ.three.map φ, ?_, fun i hi => ?_⟩, γ.exists_uniformization_lattice,
    fun i j a b => let ⟨m, ν, c, d⟩ := γ.homogeneous_triple_comparison i j a b; ⟨m, ν, c, k d⟩, fun a b s e => k (γ.sep a b s e), fun a b s e => k (γ.str a b s e)⟩
  · rw [determinant_eq_int_cast]; exact k (determinant_eq_int_cast (H := H) (R := R) ▸ γ.scaled_mul_mem_filtration)
  · have := congrArg (Int.castRingHom R').mapMatrix (γ.exists_uniformization_lattice.mem_of_coordinate_extension i hi)
    rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from coeff_derivative_recurrence i] at this
    rw [coeff_derivative_recurrence]; exact this
theorem adj_100 (σ : Std H) (i) : ∃ j, H.wt i + H.wt j = 0 := (σ.adj_100 i).imp fun _ h => h.1
theorem weight_dot_eq_neg_of_add_eq_zero (e : H.wt i + H.wt j = 0) (ν) : H.wt j ⬝ᵥ ν = -(H.wt i ⬝ᵥ ν) := by rw [eq_neg_of_add_eq_zero_right e, neg_dotProduct]
theorem adjoint_mem_marked_fiber (e : H.wt i + H.wt j = 0) (h : H.wt i ∈ Λ) : H.wt j ∈ Λ := by rw [eq_neg_of_add_eq_zero_right e]; exact neg_mem h
theorem opposite_weight_ne_zero (e : H.wt i + H.wt j = 0) (h : H.wt i ≠ 0) : H.wt j ≠ 0 := fun a => h (by simpa [a] using e)
theorem weight_ne_zero_of_dot_ne_zero (h : H.wt i ⬝ᵥ ν ≠ 0) : H.wt i ≠ 0 := fun a => h (by rw [a, zero_dotProduct])
theorem exists_prime_le_of_derivative_det_not_mem (c : InvariantPolynomialCorrespondence H i j m ν) {a} (h : 0 < H.wt a ⬝ᵥ ν) : ∃ b, H.L.c i a b ≠ 0 := by
  by_contra! e
  have := congrFun (congrFun c.exists_integral_commutator_expansion a) a
  have z : ∀ b, H.L.c i b a = 0 := fun b => by_contra fun f => by
    have := (c.norm_sq_mul_pow_le_sum_of_squares b).2; rw [H.transfer_invariant_valuation_predicate _ _ _ f, add_dotProduct, c.two] at this; omega
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, diagonal_apply_eq] at this
  simp [e, z, c.ne, h.ne'] at this
theorem mid (c : InvariantPolynomialCorrespondence H i j m ν) : ∃ a, H.L.c i a j ≠ 0 := by
  by_contra! e
  have := congrFun (congrFun c.exists_integral_commutator_expansion i) i
  rw [H.L.jac, Finset.sum_eq_zero fun k _ => by rw [e, zero_smul], Matrix.smul_apply, Matrix.smul_apply, diagonal_apply_eq,
    c.two] at this
  simp [c.ne] at this
theorem eq_and_weight_ne_zero_of_structure_ne_zero (hi : H.wt i = 0) {a b} (h : H.L.c i a b ≠ 0) : a = b ∧ H.wt a ≠ 0 := by
  have k : ∀ {i a b}, H.wt i = 0 → H.L.c i a b ≠ 0 → a = b := fun {i a b} hi h => by_contra fun e => h (by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (H.is_cartan_of_double_bracket i b hi)
    simpa [coeff_derivative_recurrence, e, eq_comm] using congrFun ht a)
  obtain rfl := k hi h
  refine ⟨rfl, fun e => ?_⟩
  obtain rfl := k e (a := a) (b := i) fun f => h (by rw [H.L.alt, f, neg_zero])
  have := H.L.alt a a a
  omega
theorem ad_basis_mul_vec_self (i) : ad H.L R (Pi.single i 1) *ᵥ Pi.single i 1 = 0 := funext fun a => by
  have := H.L.alt i i a
  simp [coeff_derivative_recurrence, show H.L.c i a i = 0 by omega]
theorem homogeneous_gradient_estimate (h : ∀ a, a ≠ i → g a j = 0) : g *ᵥ Pi.single j 1 = g i j • (Pi.single i 1 : complex_coordinate_condition n R) := funext fun a => by
  by_cases e : a = i
  · simp [e]
  · simp [e, h a e]
theorem diagonal_mul_vec_single (d : Fin n → R) (i) : diagonal d *ᵥ Pi.single i 1 = d i • (Pi.single i 1 : complex_coordinate_condition n R) := by
  rw [homogeneous_gradient_estimate (g := diagonal d) (i := i) fun a h => diagonal_apply_ne _ h, diagonal_apply_eq]

def exi_103 (u : Fin l → Rˣ) (v : Fin l → ℤ) : Rˣ := ∏ k, u k ^ v k
variable {u : Fin l → Rˣ}
theorem evaluation_add (u : Fin l → Rˣ) (v w) : exi_103 u (v + w) = exi_103 u v * exi_103 u w := by simp [exi_103, _root_.zpow_add, Finset.prod_mul_distrib]
theorem unit_product_zero (u : Fin l → Rˣ) : exi_103 u 0 = 1 := by simp [exi_103]
theorem unit_pairing_mul_left (u u' : Fin l → Rˣ) (v) : exi_103 (u * u') v = exi_103 u v * exi_103 u' v := by simp [exi_103, mul_zpow, Finset.prod_mul_distrib]
theorem unit_product_single (u : Fin l → Rˣ) (k) : exi_103 u (Pi.single k 1) = u k := by
  rw [exi_103, Finset.prod_eq_single k (fun b _ h => by simp [h]) (by simp)]; simp
theorem inv_sqrt_one_add_sq_mem {S : Subgroup Rˣ} (h : ∀ k, u k ∈ S) (v) : exi_103 u v ∈ S := prod_mem fun k _ => zpow_mem (h k) _
theorem prod_powers_eq_pow_dot_product (ν v : Fin l → ℤ) (w : Rˣ) : exi_103 (fun k => w ^ ν k) v = w ^ (v ⬝ᵥ ν) := by
  have : ∀ (s : Finset (Fin l)) (f : Fin l → ℤ), w ^ (∑ k ∈ s, f k) = ∏ k ∈ s, w ^ f k := fun s f => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s h ih => rw [Finset.sum_cons, Finset.prod_cons, _root_.zpow_add, ih]
  simp only [exi_103, dotProduct, this, ← _root_.zpow_mul, mul_comm]
variable (H) in
def exists_uniform_fixed_space_bounds (u : Fin l → Rˣ) : transform_compatible n R := diagonal fun a => (exi_103 u (H.wt a) : R)
theorem germ_map_mul_1 (u u' : Fin l → Rˣ) : exists_uniform_fixed_space_bounds H u * exists_uniform_fixed_space_bounds H u' = exists_uniform_fixed_space_bounds H (u * u') := by simp [exists_uniform_fixed_space_bounds, unit_pairing_mul_left]
theorem germ_map_one : exists_uniform_fixed_space_bounds H (1 : Fin l → Rˣ) = 1 := by simp [exists_uniform_fixed_space_bounds, exi_103]
theorem germ_inverse_identities (u : Fin l → Rˣ) : exists_uniform_fixed_space_bounds H u * exists_uniform_fixed_space_bounds H u⁻¹ = 1 := by rw [germ_map_mul_1, mul_inv_cancel, germ_map_one]
theorem cocharacter_eq_diagonal_powers (ν) (w : Rˣ) : H.exists_uniform_valuation_bound_of_is_algebraic ν w = exists_uniform_fixed_space_bounds H fun k => w ^ ν k := by simp only [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, exists_uniform_fixed_space_bounds, prod_powers_eq_pow_dot_product]
theorem mem_coordinate_space_iff : g ∈ T H A ↔ ∃ u : Fin l → Rˣ, (∀ k, u k ∈ A.toSubmonoid.units) ∧ g = exists_uniform_fixed_space_bounds H u := by
  refine ⟨fun h => ?_, ?_⟩
  · unfold T at h
    induction h using Submonoid.closure_induction with
    | mem _ h =>
      obtain ⟨ν, w, a, b, rfl⟩ := h
      exact ⟨_, fun k => zpow_mem (show w ∈ A.toSubmonoid.units from ⟨a, b⟩) _, cocharacter_eq_diagonal_powers ν w⟩
    | one => exact ⟨1, fun _ => one_mem _, germ_map_one.symm⟩
    | mul _ _ _ _ a b =>
      obtain ⟨u, a, rfl⟩ := a
      obtain ⟨v, b, rfl⟩ := b
      exact ⟨u * v, fun k => mul_mem (a k) (b k), germ_map_mul_1 u v⟩
  · rintro ⟨u, h, rfl⟩
    have : ∀ s : Finset (Fin l), (diagonal fun a => ((∏ k ∈ s, u k ^ H.wt a k : Rˣ) : R)) ∈ T H A := fun s => by
      induction s using Finset.cons_induction with
      | empty => simpa using one_mem _
      | cons k s _ ih =>
        have m : H.exists_uniform_valuation_bound_of_is_algebraic (Pi.single k 1) (u k) ∈ T H A := Submonoid.subset_closure ⟨Pi.single k 1, u k, (h k).1, (h k).2, rfl⟩
        convert mul_mem m ih using 1
        simp only [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, diagonal_mul_diagonal, Finset.prod_cons, Units.val_mul, dotProduct_single, mul_one]
    exact this _
theorem unit_parameter_mem_torus (u : Fin l → Rˣ) : exists_uniform_fixed_space_bounds H u ∈ T H (⊤ : Subring R) := mem_coordinate_space_iff.2 ⟨u, fun _ => ⟨trivial, trivial⟩, rfl⟩
theorem torus_mul_ad_basis (u : Fin l → Rˣ) (i) : exists_uniform_fixed_space_bounds H u * ad H.L R (Pi.single i 1) = (exi_103 u (H.wt i) : R) • (ad H.L R (Pi.single i 1) * exists_uniform_fixed_space_bounds H u) := by
  rw [coeff_derivative_recurrence]; ext a b
  by_cases e : H.L.c i a b = 0
  · simp [exists_uniform_fixed_space_bounds, e]
  · simp only [exists_uniform_fixed_space_bounds, diagonal_mul, mul_diagonal, Matrix.smul_apply, H.transfer_invariant_valuation_predicate _ _ _ e, evaluation_add, Units.val_mul, smul_eq_mul]; ring
theorem torus_mul_root_element (u : Fin l → Rˣ) (i) (a : R) : exists_uniform_fixed_space_bounds H u * x H i a = x H i (exi_103 u (H.wt i) * a) * exists_uniform_fixed_space_bounds H u := intertwine_root_element (torus_mul_ad_basis u i) a
theorem fixed_space_root_matrix_relation (u : Fin l → Rˣ) (i) (a : R) : x H i a * exists_uniform_fixed_space_bounds H u = exists_uniform_fixed_space_bounds H u * x H i ((exi_103 u (H.wt i))⁻¹.1 * a) := by
  rw [torus_mul_root_element, Units.mul_inv_cancel_left]
theorem torus_action_is_parabolic (u : Fin l → Rˣ) : SurjectiveParabolicLieEndomorphism H.L (exists_uniform_fixed_space_bounds H u) := bounded_ratio_multiplier_of_joint_hypotheses fun i => by
  rw [torus_mul_ad_basis, exists_uniform_fixed_space_bounds, diagonal_mul_vec_single, ad_smul_of_comm_ring, smul_mul_assoc]

theorem root_element_mem {a : R} (h : H.wt i ≠ 0) (h' : H.wt i ∈ Ψ) (ha : a ∈ A) : x H i a ∈ U H A Ψ := Submonoid.subset_closure ⟨i, h, h', a, ha, rfl⟩
theorem unipotent_membership_mono (hg : g ∈ U H A Ψ) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ h_loc_7724) : g ∈ U H A h_loc_7724 :=
  (show U H A Ψ ≤ U H A h_loc_7724 from Submonoid.closure_mono fun _ ⟨i, a, b, c⟩ => ⟨i, a, h i a b, c⟩) hg
theorem mem_of_positive_weights (hg : g ∈ U H A Ψ) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν) : g ∈ bounded_lattice_pairs_of_mem H Λ A ν := unipotent_membership_mono hg h
theorem mem_group_of_mem_torus (h : g ∈ T H A) : g ∈ G H Λ A := (le_sup_left : T H A ≤ T H A ⊔ U H A Λ) h
theorem root_element_mem_1 {a : R} (h : H.wt i ≠ 0) (h' : H.wt i ∈ Λ) (ha : a ∈ A) : x H i a ∈ G H Λ A := (le_sup_right : U H A Λ ≤ T H A ⊔ U H A Λ) (root_element_mem h h' ha)
theorem mem_group_of_mem_valued_subfield (h : g ∈ bounded_lattice_pairs_of_mem H Λ A ν) : g ∈ G H Λ A := (le_sup_right : U H A Λ ≤ T H A ⊔ U H A Λ) (unipotent_membership_mono h fun _ _ a => a.1)
theorem coordinate_mem_padic_subfield {a : R} (h' : H.wt i ∈ Λ) (h : 0 < H.wt i ⬝ᵥ ν) (ha : a ∈ A) : x H i a ∈ bounded_lattice_pairs_of_mem H Λ A ν :=
  root_element_mem (Ψ := {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν}) (weight_ne_zero_of_dot_ne_zero h.ne') ⟨h', h⟩ ha
theorem unipotent_induction {P : transform_compatible n R → Prop} (o : P 1) (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, P (x H i a))
    (m : ∀ a b, P a → P b → P (a * b)) (h : g ∈ U H A Ψ) : P g := by
  let S : Submonoid (transform_compatible n R) := ⟨⟨{g | P g}, fun a b => m _ _ a b⟩, o⟩
  have : U H A Ψ ≤ S := Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact r i a b c d)
  exact this h
theorem group_generator_induction {P : transform_compatible n R → Prop} (t : ∀ u : Fin l → Rˣ, (∀ k, u k ∈ A.toSubmonoid.units) → P (exists_uniform_fixed_space_bounds H u))
    (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∀ a ∈ A, P (x H i a)) (m : ∀ a b, P a → P b → P (a * b)) (h : g ∈ G H Λ A) : P g := by
  let S : Submonoid (transform_compatible n R) := ⟨⟨{g | P g}, fun a b => m _ _ a b⟩, by
    show P 1; rw [← germ_map_one (H := H)]; exact t 1 fun _ => one_mem _⟩
  have : G H Λ A ≤ S := sup_le (fun _ h => by obtain ⟨u, a, rfl⟩ := mem_coordinate_space_iff.1 h; exact t u a)
    (Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact r i a b c d))
  exact this h
theorem g_mono_of_inseparable_residue_comparison {A' : Subring R} (k : A ≤ A') (h : g ∈ G H Λ A) : g ∈ G H Λ A' :=
  group_generator_induction (P := (· ∈ G H Λ A')) (fun u a => mem_group_of_mem_torus (mem_coordinate_space_iff.2 ⟨u, fun s => ⟨k (a s).1, k (a s).2⟩, rfl⟩)) (fun _ a b _ c => root_element_mem_1 a b (k c))
    (fun _ _ => mul_mem) h
theorem intertwine_of_root_generators (S : Submonoid (transform_compatible n R)) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, ∃ y ∈ S, g * x H i a = y * g)
    (hu : g' ∈ U H A Ψ) : ∃ y ∈ S, g * g' = y * g :=
  unipotent_induction (P := fun u => ∃ y ∈ S, g * u = y * g) ⟨1, one_mem _, by simp⟩ h (fun a b ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ =>
    ⟨y * z, mul_mem mixed_anticommutator_eq_scaled_delta map_zeta_ratio_inv_action, by rw [← mul_assoc, y2, mul_assoc, determinant_product_equations_of_fintype, mul_assoc]⟩) hu
theorem torus_normalizes_unipotent (h : g ∈ T H A) (hu : g' ∈ U H A Ψ) : ∃ y ∈ U H A Ψ, g * g' = y * g := by
  obtain ⟨u, a, rfl⟩ := mem_coordinate_space_iff.1 h
  exact intertwine_of_root_generators _ (fun i b c d e => ⟨_, root_element_mem b c (mul_mem (inv_sqrt_one_add_sq_mem a _).1 e), torus_mul_root_element u i d⟩) hu
theorem exists_right_inverse_mem_1 (h : g ∈ T H A) : ∃ g' ∈ T H A, g * g' = 1 := by
  obtain ⟨u, a, rfl⟩ := mem_coordinate_space_iff.1 h
  exact ⟨_, mem_coordinate_space_iff.2 ⟨u⁻¹, fun k => inv_mem (a k), rfl⟩, germ_inverse_identities u⟩
theorem root_element_mul_neg (γ : PairedRepresentationBounds H R) (h : H.wt i ≠ 0) (a : R) : x H i a * x H i (-a) = 1 := by rw [γ.root_subgroup_add h, add_neg_cancel, root_element_zero]
theorem mul_reverse_mul_eq_one {a b a' b' : transform_compatible n R} (h : a * a' = 1) (h' : b * b' = 1) : a * b * (b' * a') = 1 := by
  rw [mul_assoc, ← mul_assoc b, h', one_mul, h]
theorem exists_right_inverse (γ : PairedRepresentationBounds H R) (h : g ∈ U H A Ψ) : ∃ g' ∈ U H A Ψ, g * g' = 1 :=
  unipotent_induction (P := fun g => ∃ g' ∈ U H A Ψ, g * g' = 1) ⟨1, one_mem _, one_mul _⟩ (fun _ a b c d => ⟨_, root_element_mem a b (neg_mem d), root_element_mul_neg γ a c⟩)
    (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem c a, mul_reverse_mul_eq_one b d⟩) h
theorem exists_right_inverse_mem (γ : PairedRepresentationBounds H R) (h : g ∈ G H Λ A) : ∃ g' ∈ G H Λ A, g * g' = 1 :=
  group_generator_induction (P := fun g => ∃ g' ∈ G H Λ A, g * g' = 1) (fun u a => ⟨_, mem_group_of_mem_torus (mem_coordinate_space_iff.2 ⟨u⁻¹, fun k => inv_mem (a k), rfl⟩), germ_inverse_identities u⟩)
    (fun _ a b c d => ⟨_, root_element_mem_1 a b (neg_mem d), root_element_mul_neg γ a c⟩) (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem c a, mul_reverse_mul_eq_one b d⟩) h
theorem parabolic_lie_automorphism_of_mem (γ : PairedRepresentationBounds H R) (h : g ∈ G H Λ A) : SurjectiveParabolicLieEndomorphism H.L g :=
  group_generator_induction (fun u _ => torus_action_is_parabolic u) (fun _ a _ c _ => γ.root_element_lie_automorphism a c) (fun _ _ => SurjectiveParabolicLieEndomorphism.mul) h
theorem diagonal_mem_circuit_of_zero_mem (h : 0 ∈ Ψ) (d : Fin n → R) : diagonal d ∈ HomogeneousMonomialCircuit H R Ψ := fun _ _ a => diagonal_apply_ne _ fun e => a (by simpa [e] using h)
theorem mem_homogeneous_monomial_circuit_1 (h : g ∈ G H Λ A) : g ∈ HomogeneousMonomialCircuit H R Λ :=
  group_generator_induction (P := (· ∈ HomogeneousMonomialCircuit H R Λ)) (fun _ _ => diagonal_mem_circuit_of_zero_mem (zero_mem Λ) _) (fun i _ b c _ => by
    show x H i c ∈ _
    rw [x, pow_two (ad H.L R (Pi.single i 1))]
    exact add_mem (add_mem (diagonal_mem_circuit_of_zero_mem (zero_mem Λ) _) (Submodule.smul_mem _ _ (ad_single_mem_homogeneous_circuit b)))
      (Submodule.smul_mem _ _ (mul_mem_homogeneous_circuit (ad_single_mem_homogeneous_circuit b) (ad_single_mem_homogeneous_circuit b) fun _ a _ b => add_mem a b)))
    (fun _ _ a b => mul_mem_homogeneous_circuit a b fun _ a _ b => add_mem a b) h
theorem matrix_entry_mem_1 (h2 : IsUnit (2 : A)) (h : g ∈ G H Λ A) (a b) : g a b ∈ A := by
  obtain ⟨g, -, rfl⟩ := (exists_unit_lifting_transform A h2 Λ).ge h
  exact (g a b).2

theorem SeparatedWeightBounds.tor (γ : SeparatedWeightBounds H R) (h : SurjectiveParabolicLieEndomorphism H.L g) (e : g * g' = 1) (s : g ∈ HomogeneousMonomialCircuit H R {0}) (ha : ∀ i, g i i ∈ A) : g ∈ T H A := by
  have s1 : ∀ a b, H.wt a ≠ H.wt b → g a b = 0 := fun a b f => s a b (sub_ne_zero.2 f)
  have s2 : ∀ a b, H.wt a ≠ 0 → a ≠ b → g a b = 0 := fun a b f k => s1 a b fun z => k (H.one a b z f)
  have mul_vec_eq_zero_of_det_ne_zero : ∀ a b, H.wt b ≠ 0 → a ≠ b → g a b = 0 := fun a b f k => s1 a b fun z => k (H.one b a z.symm f).symm
  have c0 : ∀ i, H.wt i = 0 → g *ᵥ Pi.single i 1 = Pi.single i 1 := fun i hi => sub_eq_zero.1 (γ.inj (by
    have d : ad H.L R (Pi.single i 1) = diagonal fun a => (H.L.c i a a : R) := by
      rw [coeff_derivative_recurrence]; ext a b
      by_cases f : a = b
      · simp [f]
      · simp [f, show H.L.c i a b = 0 from by_contra fun z => f (eq_and_weight_ne_zero_of_structure_ne_zero hi z).1]
    have z : ∀ a, H.wt a = 0 → H.L.c i a a = 0 := fun a f => by_contra fun z => (eq_and_weight_ne_zero_of_structure_ne_zero hi z).2 f
    rw [ad_sub_1, h.adjoint_matrix_eq e, show g * ad H.L R (Pi.single i 1) = ad H.L R (Pi.single i 1) * g from ?_, mul_assoc, e, mul_one, sub_self]
    rw [d]; ext a b
    rw [mul_diagonal, diagonal_mul]
    by_cases f : a = b
    · rw [f, mul_comm]
    by_cases f1 : H.wt a = 0
    · by_cases f2 : H.wt b = 0
      · simp [z a f1, z b f2]
      · simp [mul_vec_eq_zero_of_det_ne_zero a b f2 f]
    · simp [s2 a b f1 f]))
  have d0 : ∀ a b, a ≠ b → g a b = 0 := fun a b f => by
    by_cases f2 : H.wt b = 0
    · simpa [f] using congrFun (c0 b f2) a
    · exact mul_vec_eq_zero_of_det_ne_zero a b f2 f
  have d1 : ∀ a, H.wt a = 0 → g a a = 1 := fun a f => by simpa using congrFun (c0 a f) a
  obtain ⟨d, rfl⟩ : ∃ d, g = diagonal d := ⟨fun a => g a a, Matrix.ext fun a b => by
    by_cases f : a = b
    · simp [f]
    · simp [f, d0 a b f]⟩
  simp only [diagonal_apply_eq] at d1 ha
  have mu : ∀ {i a b}, H.L.c i a b ≠ 0 → d a = d i * d b := fun {i a b} f => (γ.str _ _ _ f).mul_left_cancel (by
    have := h (Pi.single i 1)
    rw [diagonal_mul_vec_single, ad_smul_of_comm_ring, coeff_derivative_recurrence] at this
    have := congrFun (congrFun this a) b
    simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, map_apply, diagonal_apply_eq, smul_eq_mul] at this
    linear_combination this)
  have op : ∀ {i j}, H.wt i + H.wt j = 0 → d i * d j = 1 := fun {i j} f => by
    by_cases z : H.wt i = 0
    · rw [d1 i z, d1 j (by simpa [z] using f), one_mul]
    obtain ⟨_, _, c, -⟩ := γ.homogeneous_triple_comparison i j z f
    obtain ⟨a, k⟩ := mid c
    rw [← mu k, d1 a ((H.transfer_invariant_valuation_predicate _ _ _ k).trans f)]
  choose b hb using γ.exists_uniformization_lattice.base.1
  choose o ho using adj_100 γ.exists_uniformization_lattice
  let u : Fin l → Rˣ := fun k => ⟨d (b k), d (o (b k)), op (ho _), (mul_comm _ _).trans (op (ho _))⟩
  have polynomial_family_relation_of_det_bound : ∀ {i j}, H.wt i + H.wt j = 0 → d i = exi_103 u (H.wt i) → d j = exi_103 u (H.wt j) := fun {i j} f k =>
    (exi_103 u (H.wt i)).isUnit.mul_left_cancel (by rw [← Units.val_mul, ← evaluation_add, f, unit_product_zero, ← k, op f, Units.val_one])
  have key : ∀ N : ℕ, ∀ i, 0 ≤ H.wt i → H.wt i ⬝ᵥ 1 < N → d i = exi_103 u (H.wt i) := fun N => by
    induction N with
    | zero => exact fun i a c => (c.not_ge (dotProduct_nonneg_of_nonneg a zero_le_one)).elim
    | succ N ih =>
      intro i a c
      by_cases z : H.wt i = 0
      · rw [d1 i z, z, unit_product_zero, Units.val_one]
      obtain ⟨_, ν, cr, -⟩ := γ.homogeneous_triple_comparison i _ z (ho i)
      obtain ⟨k, hk⟩ : ∃ k, 0 < H.wt i k * ν k := by
        by_contra! f
        have : H.wt i ⬝ᵥ ν ≤ 0 := Finset.sum_nonpos fun k _ => f k
        rw [cr.two] at this; omega
      have shifted_commutator_sandwich_eq_zero : 0 < ν k := pos_of_mul_pos_right hk (a k)
      have mul_106 : 0 < H.wt i k := pos_of_mul_pos_left hk shifted_commutator_sandwich_eq_zero.le
      obtain ⟨s, hs⟩ := exists_prime_le_of_derivative_det_not_mem cr (a := b k) (by rw [hb]; simpa using shifted_commutator_sandwich_eq_zero)
      have e1 := H.transfer_invariant_valuation_predicate _ _ _ hs
      have e2 : H.wt (o s) = H.wt i - Pi.single k 1 := by rw [eq_neg_of_add_eq_zero_right (ho s), ← hb, e1]; abel
      have := polynomial_family_relation_of_det_bound ((add_comm _ _).trans (ho s)) (ih (o s) (fun t => by
        have : 0 ≤ H.wt i t := a t
        rw [e2]
        show (0 : ℤ) ≤ H.wt i t - (Pi.single k 1 : Fin l → ℤ) t
        rw [Pi.single_apply]
        split_ifs with f
        · subst f; omega
        · omega) (by rw [e2, sub_dotProduct, single_dotProduct]; simp only [Pi.one_apply]; omega))
      exact (exi_103 u (H.wt s)).isUnit.mul_right_cancel (by rw [← Units.val_mul, ← evaluation_add, ← e1, hb, unit_product_single, ← this, ← mu hs])
  have mul_106 : ∀ i, 0 ≤ H.wt i → d i = exi_103 u (H.wt i) := fun i a => key ((H.wt i ⬝ᵥ 1).toNat + 1) i a (by omega)
  refine mem_coordinate_space_iff.2 ⟨u, fun k => ⟨ha _, ha _⟩, congrArg _ (funext fun i => (γ.exists_uniformization_lattice.base.2 i).elim (mul_106 i) fun a => ?_)⟩
  exact polynomial_family_relation_of_det_bound ((add_comm _ _).trans (ho i)) (mul_106 _ (by rw [eq_neg_of_add_eq_zero_right (ho i)]; exact neg_nonneg.2 a))

end finite_scale_index.growth_subalgebra.binary_lie_comparison_property
