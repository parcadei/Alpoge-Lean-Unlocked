import Mathlib
import P.IntegralLieBracketBasis_M19799
import P.AdjointRelationOfTraceSqEq_M67109
set_option autoImplicit false
noncomputable section

namespace finite_scale_index.growth_subalgebra.MatrixIdeal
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

end finite_scale_index.growth_subalgebra.MatrixIdeal

namespace finite_scale_index.growth_subalgebra
open Matrix
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)

variable {n l : ℕ} {O : Type} [CommRing O]

def matrix_congruence_condition_3 (J : Ideal O) (M : transform_compatible n O) : Prop := ∀ i j, M i j ∈ J
def vector_congruent_zero (J : Ideal O) (v : complex_coordinate_condition n O) : Prop := ∀ i, v i ∈ J

section h_loc_343
variable {J J' : Ideal O} {M N : transform_compatible n O}
theorem matrix_congruence_add (h : matrix_congruence_condition_3 J M) (h' : matrix_congruence_condition_3 J N) : matrix_congruence_condition_3 J (M + N) := fun i j => by
  rw [Matrix.add_apply]; exact J.add_mem (h i j) (h' i j)
theorem matrix_congruence_sub (h : matrix_congruence_condition_3 J M) (h' : matrix_congruence_condition_3 J N) : matrix_congruence_condition_3 J (M - N) := fun i j => by
  rw [Matrix.sub_apply]; exact J.sub_mem (h i j) (h' i j)
theorem matrix_congruence_zero : matrix_congruence_condition_3 J (0 : transform_compatible n O) := fun i j => by rw [Matrix.zero_apply]; exact J.zero_mem
theorem matrix_congruence_mono (blo_104 : J ≤ J') (h : matrix_congruence_condition_3 J M) : matrix_congruence_condition_3 J' M := fun i j => blo_104 (h i j)
theorem matrix_congruence_mul_2 (h : matrix_congruence_condition_3 J M) (h' : matrix_congruence_condition_3 J' N) : matrix_congruence_condition_3 (J * J') (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (h i k) (h' k j)
theorem matrix_congruence_mul_1 (h' : matrix_congruence_condition_3 J N) : matrix_congruence_condition_3 J (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_left _ (h' k j)
theorem matrix_congruence_mul_right (h : matrix_congruence_condition_3 J M) : matrix_congruence_condition_3 J (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_right _ (h i k)
theorem matrix_congruence_smul_of_mem {a : O} (ha : a ∈ J) (M : transform_compatible n O) : matrix_congruence_condition_3 J (a • M) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]; exact J.mul_mem_right _ ha
theorem matrix_congruence_list_sum {L : List (transform_compatible n O)} (h : ∀ M ∈ L, matrix_congruence_condition_3 J M) : matrix_congruence_condition_3 J L.sum := by
  induction L with
  | nil => exact matrix_congruence_zero
  | cons M L ih =>
    rw [List.sum_cons]
    exact matrix_congruence_add (h M List.mem_cons_self) (ih fun N hN => h N (List.mem_cons_of_mem _ hN))
theorem matrix_congruence_mul_vec (h : matrix_congruence_condition_3 J M) (v : complex_coordinate_condition n O) : vector_congruent_zero J (M *ᵥ v) := fun i => by
  simp only [mulVec, dotProduct]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_right _ (h i k)
theorem ideal_mul_vec {v : complex_coordinate_condition n O} (h : matrix_congruence_condition_3 J M) (h' : vector_congruent_zero J' v) : vector_congruent_zero (J * J') (M *ᵥ v) := fun i => by
  simp only [mulVec, dotProduct]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (h i k) (h' k)
end h_loc_343

section X
variable (H : WeightedLieBasis n l)

def elementary_matrix_1 (h2 : O) (i : Fin n) (a : O) : transform_compatible n O :=
  1 + a • ad H.L O (Pi.single i 1) + (h2 * a ^ 2) • ad H.L O (Pi.single i 1) ^ 2
def coordinate_list_transform (h2 : O) (L : List (Fin n)) (a : Fin n → O) : transform_compatible n O := (L.map fun i => elementary_matrix_1 H h2 i (a i)).prod

variable {H} {I : Ideal O} {h2 : O}

theorem generator_sub_one_congruent {a : O} (ha : a ∈ I) (i : Fin n) : matrix_congruence_condition_3 I (elementary_matrix_1 H h2 i a - 1) := by
  rw [elementary_matrix_1, add_assoc, add_sub_cancel_left]
  exact matrix_congruence_add (matrix_congruence_smul_of_mem ha _) (matrix_congruence_smul_of_mem (I.mul_mem_left _ (I.pow_mem_of_mem ha 2 two_pos)) _)

theorem coordinate_transform_sub_one_congruent (L : List (Fin n)) {a : Fin n → O} (ha : ∀ i, a i ∈ I) : matrix_congruence_condition_3 I (coordinate_list_transform H h2 L a - 1) := by
  induction L with
  | nil => simp only [coordinate_list_transform, List.map_nil, List.prod_nil, sub_self]; exact matrix_congruence_zero
  | cons i L ih =>
    simp only [coordinate_list_transform, List.map_cons, List.prod_cons] at ih ⊢
    rw [show elementary_matrix_1 H h2 i (a i) * (L.map fun i => elementary_matrix_1 H h2 i (a i)).prod - 1 =
      (elementary_matrix_1 H h2 i (a i) - 1) * (L.map fun i => elementary_matrix_1 H h2 i (a i)).prod + ((L.map fun i => elementary_matrix_1 H h2 i (a i)).prod - 1) by noncomm_ring]
    exact matrix_congruence_add (matrix_congruence_mul_right (generator_sub_one_congruent (ha i) i)) ih

theorem transform_sub_linear_mem {a b : O} {m : ℕ} (ha : a ∈ I) (hb : b ∈ I) (hab : a - b ∈ I ^ m) (i : Fin n) :
    matrix_congruence_condition_3 (I ^ (m + 1)) (elementary_matrix_1 H h2 i a - elementary_matrix_1 H h2 i b - (a - b) • ad H.L O (Pi.single i 1)) := by
  have e : elementary_matrix_1 H h2 i a - elementary_matrix_1 H h2 i b - (a - b) • ad H.L O (Pi.single i 1) =
      (h2 * (a + b) * (a - b)) • ad H.L O (Pi.single i 1) ^ 2 := by
    simp only [elementary_matrix_1]; module
  rw [e]
  refine matrix_congruence_smul_of_mem ?_ _
  rw [pow_succ, mul_comm (h2 * (a + b)) (a - b)]
  exact Ideal.mul_mem_mul hab (I.mul_mem_left _ (I.add_mem ha hb))

theorem coordinate_transform_linear_remainder (L : List (Fin n)) {a b : Fin n → O} {m : ℕ} (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hab : ∀ i, a i - b i ∈ I ^ m) : matrix_congruence_condition_3 (I ^ (m + 1)) (coordinate_list_transform H h2 L a - coordinate_list_transform H h2 L b -
      (L.map fun i => (a i - b i) • ad H.L O (Pi.single i 1)).sum) := by
  induction L with
  | nil => simp only [coordinate_list_transform, List.map_nil, List.prod_nil, List.sum_nil, sub_self]; exact matrix_congruence_zero
  | cons i L ih =>
    simp only [coordinate_list_transform, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
    set P := (L.map fun i => elementary_matrix_1 H h2 i (a i)).prod
    set Q := (L.map fun i => elementary_matrix_1 H h2 i (b i)).prod
    set S := (L.map fun i => (a i - b i) • ad H.L O (Pi.single i 1)).sum
    set X := elementary_matrix_1 H h2 i (a i)
    set Y := elementary_matrix_1 H h2 i (b i)
    set D := (a i - b i) • ad H.L O (Pi.single i 1)
    have hS : matrix_congruence_condition_3 (I ^ m) S := matrix_congruence_list_sum fun M hM => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
      exact matrix_congruence_smul_of_mem (hab j) _
    have hPQ : matrix_congruence_condition_3 (I ^ m) (P - Q) := by
      rw [show P - Q = (P - Q - S) + S by abel]
      exact matrix_congruence_add (matrix_congruence_mono (Ideal.pow_le_pow_right m.le_succ) ih) hS
    rw [show X * P - Y * Q - (D + S) = (X - Y - D) * P + D * (P - 1) + (Y - 1) * (P - Q) + (P - Q - S) by noncomm_ring]
    refine matrix_congruence_add (matrix_congruence_add (matrix_congruence_add (matrix_congruence_mul_right (transform_sub_linear_mem (ha i) (hb i) (hab i) i)) ?_) ?_) ih
    · rw [smul_mul_assoc, pow_succ]
      intro r s
      rw [Matrix.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_mul (hab i) (matrix_congruence_mul_1 (coordinate_transform_sub_one_congruent L ha) r s)
    · rw [pow_succ']
      exact matrix_congruence_mul_2 (generator_sub_one_congruent (hb i) i) hPQ
end X

section LocalProjectiveCoordinates
variable {H : WeightedLieBasis n l}

theorem structure_constant_eq_zero_of_weight_zero {k m i : Fin n} (hk : H.wt k = 0) (hm : m ≠ i) : H.L.c k m i = 0 := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (H.is_cartan_of_double_bracket k i hk)
  have := congrFun hr m
  simp [ad, Pi.single_apply, hm, mulVec, dotProduct] at this
  simpa [eq_comm] using this

theorem ad_mul_vec_antisymm_5 (x y : complex_coordinate_condition n O) : ad H.L O x *ᵥ y = -(ad H.L O y *ᵥ x) := by
  ext m
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Pi.neg_apply,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [H.L.alt j k m]; push_cast; ring

theorem ad_apply_eq_sum_2 (y : complex_coordinate_condition n O) (m i : Fin n) : ad H.L O y m i = ∑ k, y k * (H.L.c k m i : O) := by
  simp [ad, Matrix.sum_apply]

theorem ad_diagonal_mul_vec_single {y₀ : complex_coordinate_condition n O} (hy : LocalProjectiveCoordinates H y₀) (i : Fin n) :
    ad H.L O y₀ *ᵥ Pi.single i 1 = ad H.L O y₀ i i • Pi.single i 1 := by
  ext m
  rw [mulVec_single_one]
  by_cases hm : m = i
  · subst hm; simp
  · simp only [Pi.smul_apply, Pi.single_apply, hm, if_false, smul_eq_mul, mul_zero, transpose_apply]
    show ad H.L O y₀ m i = 0
    rw [ad_apply_eq_sum_2]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : H.wt k = 0
    · rw [structure_constant_eq_zero_of_weight_zero hk hm]; simp
    · rw [hy k hk, zero_mul]

theorem ad_single_mul_vec_diagonal {y₀ : complex_coordinate_condition n O} (hy : LocalProjectiveCoordinates H y₀) (i : Fin n) :
    ad H.L O (Pi.single i 1) *ᵥ y₀ = -(ad H.L O y₀ i i • Pi.single i 1) := by
  rw [ad_mul_vec_antisymm_5, ad_diagonal_mul_vec_single hy]
end LocalProjectiveCoordinates

section NaturalScalarFamilyCondition
variable (H : WeightedLieBasis n l)
def matrix_index_list : List (Fin n) := (Finset.univ.filter fun i => H.wt i ≠ 0).toList
def integral_coordinate_transform (h2 : O) (y : complex_coordinate_condition n O) (a : Fin n → O) : complex_coordinate_condition n O := coordinate_list_transform H h2 (matrix_index_list H) a *ᵥ y
def coordinate_correction (h2 : O) (y₀ y : complex_coordinate_condition n O) (a : Fin n → O) : Fin n → O := fun i =>
  if H.wt i ≠ 0 then a i + Ring.inverse (ad H.L O y₀ i i) * integral_coordinate_transform H h2 y a i else 0
variable {H}

theorem list_sum_mul_vec (L : List (Fin n)) (f : Fin n → transform_compatible n O) (v : complex_coordinate_condition n O) :
    (L.map f).sum *ᵥ v = (L.map fun j => f j *ᵥ v).sum := by
  induction L with
  | nil => simp
  | cons j L ih => simp [add_mulVec, ih]

theorem smul_matrix_mul_vec_4 (d : O) (M : transform_compatible n O) (v : complex_coordinate_condition n O) : (d • M) *ᵥ v = d • (M *ᵥ v) := by
  ext m; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem sum_ad_mul_vec_diagonal {y₀ : complex_coordinate_condition n O} (hy : LocalProjectiveCoordinates H y₀) (d : Fin n → O) :
    ((matrix_index_list H).map fun j => d j • ad H.L O (Pi.single j 1)).sum *ᵥ y₀ = fun i =>
      if H.wt i ≠ 0 then -(d i * ad H.L O y₀ i i) else 0 := by
  rw [list_sum_mul_vec]
  simp only [smul_matrix_mul_vec_4, ad_single_mul_vec_diagonal hy, matrix_index_list, Finset.sum_toList]
  ext m
  simp [Finset.sum_apply, Pi.single_apply]
  split_ifs <;> simp

theorem exists_integral_congruence_correction (I : Ideal O) [IsAdicComplete I O] {h2 : O} (h2s : 2 * h2 = 1) (y₀ y : complex_coordinate_condition n O) (hy0 : LocalProjectiveCoordinates H y₀)
    (hu : ∀ i, H.wt i ≠ 0 → IsUnit (ad H.L O y₀ i i)) (hy : ∀ i, (y - y₀) i ∈ I) :
    ∃ k ∈ H.K (⊤ : Subring O), coordinate_integrality_condition_1 I k 1 ∧ LocalProjectiveCoordinates H (k *ᵥ y) := by
  classical
  have h_mem_1697 : ∀ a : Fin n → O, (∀ i, a i ∈ I) → ∀ i, coordinate_correction H h2 y₀ y a i ∈ I := by
    intro a ha i
    simp only [coordinate_correction]
    split_ifs with hi
    · refine I.add_mem (ha i) (I.mul_mem_left _ ?_)
      have e : integral_coordinate_transform H h2 y a = (coordinate_list_transform H h2 (matrix_index_list H) a - 1) *ᵥ y + (y - y₀) + y₀ := by
        simp only [integral_coordinate_transform, sub_mulVec, one_mulVec]; abel
      rw [e, Pi.add_apply, Pi.add_apply, hy0 i hi, add_zero]
      exact I.add_mem (matrix_congruence_mul_vec (coordinate_transform_sub_one_congruent _ ha) y i) (hy i)
    · exact I.zero_mem
  have hco_100 : ∀ (m : ℕ) (a b : Fin n → O), (∀ i, a i ∈ I) → (∀ i, b i ∈ I) → (∀ i, a i - b i ∈ I ^ m) →
      ∀ i, coordinate_correction H h2 y₀ y a i - coordinate_correction H h2 y₀ y b i ∈ I ^ (m + 1) := by
    intro m a b ha hb hab i
    simp only [coordinate_correction]
    split_ifs with hi
    · set S := ((matrix_index_list H).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum with h_loc_17124
      have hS : matrix_congruence_condition_3 (I ^ m) S := matrix_congruence_list_sum fun M hM => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
        exact matrix_congruence_smul_of_mem (hab j) _
      have e : integral_coordinate_transform H h2 y a - integral_coordinate_transform H h2 y b = (coordinate_list_transform H h2 (matrix_index_list H) a - coordinate_list_transform H h2 (matrix_index_list H) b - S) *ᵥ y +
          S *ᵥ (y - y₀) + S *ᵥ y₀ := by
        simp only [integral_coordinate_transform, sub_mulVec, mulVec_sub]; abel
      have e' := congrFun e i
      simp only [Pi.sub_apply, Pi.add_apply] at e'
      have hR : ((coordinate_list_transform H h2 (matrix_index_list H) a - coordinate_list_transform H h2 (matrix_index_list H) b - S) *ᵥ y) i + (S *ᵥ (y - y₀)) i ∈ I ^ (m + 1) :=
        Ideal.add_mem _ (matrix_congruence_mul_vec (coordinate_transform_linear_remainder _ ha hb hab) y i) (by rw [pow_succ]; exact ideal_mul_vec hS hy i)
      have h_loc_5880 : (S *ᵥ y₀) i = -((a i - b i) * ad H.L O y₀ i i) := by
        rw [h_loc_17124, sum_ad_mul_vec_diagonal hy0]; simp [hi]
      have hinv : Ring.inverse (ad H.L O y₀ i i) * ad H.L O y₀ i i = 1 := Ring.inverse_mul_cancel _ (hu i hi)
      have : a i + Ring.inverse (ad H.L O y₀ i i) * integral_coordinate_transform H h2 y a i - (b i + Ring.inverse (ad H.L O y₀ i i) * integral_coordinate_transform H h2 y b i) =
          Ring.inverse (ad H.L O y₀ i i) * (((coordinate_list_transform H h2 (matrix_index_list H) a - coordinate_list_transform H h2 (matrix_index_list H) b - S) *ᵥ y) i + (S *ᵥ (y - y₀)) i) +
          (a i - b i) * (1 - Ring.inverse (ad H.L O y₀ i i) * ad H.L O y₀ i i) := by
        have e2 : integral_coordinate_transform H h2 y a i = integral_coordinate_transform H h2 y b i + (((coordinate_list_transform H h2 (matrix_index_list H) a - coordinate_list_transform H h2 (matrix_index_list H) b - S) *ᵥ y) i +
          (S *ᵥ (y - y₀)) i) + -((a i - b i) * ad H.L O y₀ i i) := by rw [← h_loc_5880]; linear_combination e'
        rw [e2]; ring
      rw [this, hinv, sub_self, mul_zero, add_zero]
      exact Ideal.mul_mem_left _ _ hR
    · simp
  let sq : ℕ → Fin n → O := fun k => (coordinate_correction H h2 y₀ y)^[k] 0
  have h_loc_9712 : ∀ k, sq (k + 1) = coordinate_correction H h2 y₀ y (sq k) := fun k => Function.iterate_succ_apply' _ _ _
  have h_mem_2399 : ∀ k i, sq k i ∈ I := by
    intro k
    induction k with
    | zero => intro i; exact I.zero_mem
    | succ k ih => intro i; rw [h_loc_9712]; exact h_mem_1697 _ ih i
  have hd : ∀ k i, sq (k + 1) i - sq k i ∈ I ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro i; rw [h_loc_9712, zero_add, pow_one]; exact I.sub_mem (h_mem_1697 _ (h_mem_2399 0) i) (h_mem_2399 0 i)
    | succ k ih =>
      intro i
      have := hco_100 (k + 1) (sq (k + 1)) (sq k) (h_mem_2399 _) (h_mem_2399 _) ih i
      rwa [← h_loc_9712 (k + 1), ← h_loc_9712 k] at this
  have hc : ∀ m k, m ≤ k → ∀ i, sq k i - sq m i ∈ I ^ m := by
    intro m k hk
    induction k, hk using Nat.le_induction with
    | base => intro i; rw [sub_self]; exact zero_mem _
    | succ k hk ih =>
      intro i
      rw [show sq (k + 1) i - sq m i = (sq (k + 1) i - sq k i) + (sq k i - sq m i) by ring]
      exact add_mem (Ideal.pow_le_pow_right (by omega) (hd k i)) (ih i)
  have orbit_height : ∀ (J : Ideal O) (x z : O), x ≡ z [SMOD (J • ⊤ : Submodule O O)] ↔ x - z ∈ J := by
    intro J x z
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hlim : ∀ i, ∃ L : O, ∀ k, sq k i - L ∈ I ^ k := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun k => sq k i) (fun {m k} uniform_intermediate_valuation_condition_1 => by
      rw [orbit_height]; rw [← neg_sub]; exact neg_mem (hc m k uniform_intermediate_valuation_condition_1 i))
    exact ⟨L, fun k => (orbit_height _ _ _).1 (hL k)⟩
  choose L hL using hlim
  have h_loc_6367 : ∀ i, L i ∈ I := fun i => by
    have := hL i 1
    rw [pow_one] at this
    rw [show L i = sq 1 i - (sq 1 i - L i) by ring]
    exact I.sub_mem (h_mem_2399 1 i) this
  have hfix : ∀ i, coordinate_correction H h2 y₀ y L i = L i := by
    intro i
    rw [← sub_eq_zero]
    refine IsHausdorff.haus' (I := I) _ fun k => (orbit_height _ _ _).2 ?_
    rw [sub_zero, show coordinate_correction H h2 y₀ y L i - L i = (coordinate_correction H h2 y₀ y L i - coordinate_correction H h2 y₀ y (sq k) i) + (sq (k + 1) i - L i) by
      rw [h_loc_9712]; ring]
    refine add_mem (Ideal.pow_le_pow_right k.le_succ (hco_100 k L (sq k) h_loc_6367 (h_mem_2399 k) (fun j => ?_) i))
      (Ideal.pow_le_pow_right k.le_succ (hL i (k + 1)))
    rw [← neg_sub]; exact neg_mem (hL j k)
  refine ⟨coordinate_list_transform H h2 (matrix_index_list H) L, ?_, fun i j => coordinate_transform_sub_one_congruent _ h_loc_6367 i j, fun i hi => ?_⟩
  · refine Submonoid.list_prod_mem _ fun g hg => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
    have hj' : H.wt j ≠ 0 := by simpa [matrix_index_list] using hj
    exact Submonoid.subset_closure (Or.inr ⟨j, hj', L j, trivial, h2, h2s, rfl⟩)
  · have h := hfix i
    simp only [coordinate_correction, hi, ne_eq, not_false_eq_true, if_true, add_eq_left] at h
    have h' := congrArg (ad H.L O y₀ i i * ·) h
    simp only [mul_zero, ← mul_assoc, Ring.mul_inverse_cancel _ (hu i hi), one_mul] at h'
    exact h'
end NaturalScalarFamilyCondition

section h_arg_10146
open finite_scale_index.L finite_scale_index.growth_subalgebra.MatrixIdeal
variable {H : WeightedLieBasis n l}

theorem transform_congr_ideal_pow (I : Ideal O) [IsAdicComplete I O] (Φ : (Fin n → O) → Fin n → O)
    (h_mem_1697 : ∀ a, (∀ i, a i ∈ I) → ∀ i, Φ a i ∈ I)
    (hco_100 : ∀ (m : ℕ) (a b : Fin n → O), (∀ i, a i ∈ I) → (∀ i, b i ∈ I) → (∀ i, a i - b i ∈ I ^ m) →
      ∀ i, Φ a i - Φ b i ∈ I ^ (m + 1)) :
    ∃ L : Fin n → O, (∀ i, L i ∈ I) ∧ Φ L = L := by
  let sq : ℕ → Fin n → O := fun k => Φ^[k] 0
  have h_loc_9712 : ∀ k, sq (k + 1) = Φ (sq k) := fun k => Function.iterate_succ_apply' _ _ _
  have h_mem_2399 : ∀ k i, sq k i ∈ I := by
    intro k
    induction k with
    | zero => intro i; exact I.zero_mem
    | succ k ih => intro i; rw [h_loc_9712]; exact h_mem_1697 _ ih i
  have hd : ∀ k i, sq (k + 1) i - sq k i ∈ I ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro i; rw [h_loc_9712, zero_add, pow_one]; exact I.sub_mem (h_mem_1697 _ (h_mem_2399 0) i) (h_mem_2399 0 i)
    | succ k ih =>
      intro i
      have := hco_100 (k + 1) (sq (k + 1)) (sq k) (h_mem_2399 _) (h_mem_2399 _) ih i
      rwa [← h_loc_9712 (k + 1), ← h_loc_9712 k] at this
  have hc : ∀ m k, m ≤ k → ∀ i, sq k i - sq m i ∈ I ^ m := by
    intro m k hk
    induction k, hk using Nat.le_induction with
    | base => intro i; rw [sub_self]; exact zero_mem _
    | succ k hk ih =>
      intro i
      rw [show sq (k + 1) i - sq m i = (sq (k + 1) i - sq k i) + (sq k i - sq m i) by ring]
      exact add_mem (Ideal.pow_le_pow_right (by omega) (hd k i)) (ih i)
  have orbit_height : ∀ (J : Ideal O) (x z : O), x ≡ z [SMOD (J • ⊤ : Submodule O O)] ↔ x - z ∈ J := by
    intro J x z
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hlim : ∀ i, ∃ L : O, ∀ k, sq k i - L ∈ I ^ k := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun k => sq k i) (fun {m k} uniform_intermediate_valuation_condition_1 => by
      rw [orbit_height]; rw [← neg_sub]; exact neg_mem (hc m k uniform_intermediate_valuation_condition_1 i))
    exact ⟨L, fun k => (orbit_height _ _ _).1 (hL k)⟩
  choose L hL using hlim
  have h_loc_6367 : ∀ i, L i ∈ I := fun i => by
    have := hL i 1
    rw [pow_one] at this
    rw [show L i = sq 1 i - (sq 1 i - L i) by ring]
    exact I.sub_mem (h_mem_2399 1 i) this
  refine ⟨L, h_loc_6367, funext fun i => ?_⟩
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := I) _ fun k => (orbit_height _ _ _).2 ?_
  rw [sub_zero, show Φ L i - L i = (Φ L i - Φ (sq k) i) + (sq (k + 1) i - L i) by rw [h_loc_9712]; ring]
  refine add_mem (Ideal.pow_le_pow_right k.le_succ (hco_100 k L (sq k) h_loc_6367 (h_mem_2399 k) (fun j => ?_) i))
    (Ideal.pow_le_pow_right k.le_succ (hL i (k + 1)))
  rw [← neg_sub]; exact neg_mem (hL j k)

theorem coordinate_list_transform_reverse_neg (γ : PairedRepresentationBounds H O) (L : List (Fin n)) (hL : ∀ i ∈ L, H.wt i ≠ 0) (a : Fin n → O) :
    coordinate_list_transform H (Ring.inverse 2) L a * coordinate_list_transform H (Ring.inverse 2) L.reverse (-a) = 1 := by
  induction L with
  | nil => simp [coordinate_list_transform]
  | cons i L ih =>
    have hx : elementary_matrix_1 H (Ring.inverse 2) i (a i) * elementary_matrix_1 H (Ring.inverse 2) i ((-a) i) = 1 :=
      root_element_mul_neg γ (hL i List.mem_cons_self) (a i)
    have ih' := ih fun j hj => hL j (List.mem_cons_of_mem _ hj)
    simp only [coordinate_list_transform, List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] at ih' ⊢
    rw [mul_assoc, ← mul_assoc (List.prod _), ih', one_mul, hx]

theorem coordinate_transform_mem_group {Λ : IntegralLieBracketBasis l} (L : List (Fin n)) (hL : ∀ i ∈ L, H.wt i ≠ 0 ∧ H.wt i ∈ Λ) (a : Fin n → O) :
    coordinate_list_transform H (Ring.inverse 2) L a ∈ G H Λ (⊤ : Subring O) := by
  refine Submonoid.list_prod_mem _ fun g hg => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
  exact root_element_mem_1 (hL j hj).1 (hL j hj).2 (Subring.mem_top _)

theorem pairing_eq_zero_of_weight_sum_ne_zero_2 {j k : Fin n} (h : H.wt j + H.wt k ≠ 0) : finite_scale_index.scaled_mul_mem_filtration H.L O j k = 0 := by
  have : (H.L.c j * H.L.c k).trace = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_contra eva_108
    have h1 := H.transfer_invariant_valuation_predicate j b a (left_ne_zero_of_mul eva_108)
    have h2 := H.transfer_invariant_valuation_predicate k a b (right_ne_zero_of_mul eva_108)
    exact h (funext fun t => by
      have e1 := congrFun h1 t
      have e2 := congrFun h2 t
      simp only [Pi.add_apply, Pi.zero_apply] at e1 e2 ⊢
      omega)
  simp [finite_scale_index.scaled_mul_mem_filtration, this]

theorem trace_ad_mul_ad_eq_scaled_form (j k : Fin n) : (ad H.L O (Pi.single j 1) * ad H.L O (Pi.single k 1)).trace = finite_scale_index.scaled_mul_mem_filtration H.L O j k := by
  rw [← dot_killing_mul_vec_eq_trace_2, single_one_dotProduct, mulVec_single_one]; rfl

theorem trace_diagonal_mul_ad_eq_zero {k : Fin n} (hk : H.wt k ≠ 0) (v : Fin n → O) : (diagonal v * ad H.L O (Pi.single k 1)).trace = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Matrix.diag_apply, diagonal_mul, coeff_derivative_recurrence, Matrix.map_apply]
  by_cases h : H.L.c k a a = 0
  · rw [h, Int.cast_zero, mul_zero]
  · exact absurd (by have := congrFun (H.transfer_invariant_valuation_predicate k a a h); funext t; have := congrFun (H.transfer_invariant_valuation_predicate k a a h) t; simp only [Pi.add_apply] at this; simp only [Pi.zero_apply]; omega) hk

theorem ideal_vector_mul_vec {J : Ideal O} {v : complex_coordinate_condition n O} (h : vector_congruent_zero J v) (A : transform_compatible n O) : vector_congruent_zero J (A *ᵥ v) := fun i => by
  simp only [mulVec, dotProduct]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_left _ (h k)

theorem matrix_congruence_ad {J : Ideal O} {v : complex_coordinate_condition n O} (h : vector_congruent_zero J v) : matrix_congruence_condition_3 J (ad H.L O v) := fun i j => by
  rw [ad_apply_eq_sum_2]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_right _ (h k)

theorem trace_mem_of_matrix_congruence {J : Ideal O} {M : transform_compatible n O} (h : matrix_congruence_condition_3 J M) : M.trace ∈ J :=
  Ideal.sum_mem _ fun a _ => h a a

theorem exists_ideal_vector_of_trace (γ : PairedRepresentationBounds H O) {J J' : Ideal O} {Y : transform_compatible n O} (hY : matrix_congruence_condition_3 J Y)
    (hd : ∀ j, matrix_congruence_condition_3 J' (ad H.L O (Y *ᵥ Pi.single j 1) - (Y * ad H.L O (Pi.single j 1) - ad H.L O (Pi.single j 1) * Y))) :
    ∃ w : complex_coordinate_condition n O, vector_congruent_zero J w ∧ matrix_congruence_condition_3 J' (Y - ad H.L O w) := by
  have dif_105 : IsUnit (finite_scale_index.scaled_mul_mem_filtration H.L O).det := γ.scaled_mul_mem_filtration
  set v : complex_coordinate_condition n O := fun j => (ad H.L O (Pi.single j 1) * Y).trace
  set y := (finite_scale_index.scaled_mul_mem_filtration H.L O)⁻¹ *ᵥ v
  have hy : finite_scale_index.scaled_mul_mem_filtration H.L O *ᵥ y = v := by rw [mulVec_mulVec, mul_nonsing_inv _ dif_105, one_mulVec]
  have h_le_771 : vector_congruent_zero J v := fun j => trace_mem_of_matrix_congruence (matrix_congruence_mul_1 hY)
  refine ⟨y, ideal_vector_mul_vec h_le_771 _, ?_⟩
  have h1 : ∀ w, (ad H.L O w * (Y - ad H.L O y)).trace = 0 := fun w => by
    rw [mul_sub, trace_sub, ← dot_killing_mul_vec_eq_trace_2, hy, adjoint_matrix_eq, Finset.sum_mul, trace_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, trace_smul, smul_eq_mul]
  set D := Y - ad H.L O y
  intro a i
  have hcol : vector_congruent_zero J' (finite_scale_index.scaled_mul_mem_filtration H.L O *ᵥ (D *ᵥ Pi.single i 1)) := fun j => by
    have key : (ad H.L O (Pi.single j 1) * (D * ad H.L O (Pi.single i 1) - ad H.L O (Pi.single i 1) * D)).trace = 0 := by
      have := h1 (ad H.L O (Pi.single i 1) *ᵥ Pi.single j 1)
      rw [ad_mul_vec_eq_commutator] at this
      have e1 : (ad H.L O (Pi.single j 1) * (D * ad H.L O (Pi.single i 1))).trace =
          (ad H.L O (Pi.single i 1) * ad H.L O (Pi.single j 1) * D).trace := by
        rw [← mul_assoc, trace_mul_comm, ← mul_assoc]
      rw [mul_sub, trace_sub, e1, ← mul_assoc, ← trace_sub, ← sub_mul]
      exact this
    have e2 : ad H.L O (D *ᵥ Pi.single i 1) = (ad H.L O (Y *ᵥ Pi.single i 1) - (Y * ad H.L O (Pi.single i 1) -
        ad H.L O (Pi.single i 1) * Y)) + (D * ad H.L O (Pi.single i 1) - ad H.L O (Pi.single i 1) * D) := by
      simp only [D, sub_mulVec, ad_sub_1, ad_mul_vec_eq_commutator]; noncomm_ring
    rw [← single_one_dotProduct j (_ *ᵥ _), dot_killing_mul_vec_eq_trace_2, e2, mul_add, trace_add, key, add_zero]
    exact trace_mem_of_matrix_congruence (matrix_congruence_mul_1 (hd i))
  have : D *ᵥ Pi.single i 1 = (finite_scale_index.scaled_mul_mem_filtration H.L O)⁻¹ *ᵥ (finite_scale_index.scaled_mul_mem_filtration H.L O *ᵥ (D *ᵥ Pi.single i 1)) := by
    rw [mulVec_mulVec, nonsing_inv_mul _ dif_105, one_mulVec]
  have h2 := ideal_vector_mul_vec hcol (finite_scale_index.scaled_mul_mem_filtration H.L O)⁻¹ a
  rw [← this, mulVec_single_one] at h2
  exact h2
end h_arg_10146

section h_arg_5659
open finite_scale_index.L finite_scale_index.growth_subalgebra.MatrixIdeal
variable (H : WeightedLieBasis n l) (Λ : IntegralLieBracketBasis l)

open Classical in
def variable_order : List (Fin n) := (Finset.univ.filter fun i => H.wt i ≠ 0 ∧ H.wt i ∈ Λ).toList

theorem mem_variable_order_iff (i : Fin n) : i ∈ variable_order H Λ ↔ H.wt i ≠ 0 ∧ H.wt i ∈ Λ := by
  classical
  simp [variable_order]

variable (u₀ : Fin l → Oˣ) (g : transform_compatible n O) (op : Fin n → Fin n)
def diagonal_transform (a : Fin n → O) : transform_compatible n O :=
  coordinate_list_transform H (Ring.inverse 2) (variable_order H Λ) a * g * coordinate_list_transform H (Ring.inverse 2) (variable_order H Λ).reverse (-a)
def matrix_coordinate (M : transform_compatible n O) (i : Fin n) : O :=
  Ring.inverse (finite_scale_index.scaled_mul_mem_filtration H.L O i (op i)) * ((exists_uniform_fixed_space_bounds H u₀⁻¹ * M - 1) * ad H.L O (Pi.single (op i) 1)).trace
open Classical in
def transform_coordinates_1 (a : Fin n → O) : Fin n → O := fun i =>
  if H.wt i ≠ 0 ∧ H.wt i ∈ Λ then
    a i - Ring.inverse (((exi_103 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) * matrix_coordinate H u₀ op (diagonal_transform H Λ g a) i else 0

variable {H Λ u₀ g op} {I : Ideal O}

theorem sum_ad_sub_eq_neg (L : List (Fin n)) (a b : Fin n → O) :
    (L.map fun j => ((-a) j - (-b) j) • ad H.L O (Pi.single j 1)).sum = -(L.map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum := by
  induction L with
  | nil => simp
  | cons j L ih =>
    simp only [List.map_cons, List.sum_cons, ih, Pi.neg_apply, neg_add]
    congr 1
    rw [← neg_smul]; congr 1; ring

theorem torus_inv_mul (u : Fin l → Oˣ) : exists_uniform_fixed_space_bounds H u⁻¹ * exists_uniform_fixed_space_bounds H u = 1 := by
  rw [germ_map_mul_1, inv_mul_cancel, germ_map_one]

theorem diagonal_transform_congruent (hg : matrix_congruence_condition_3 I (g - exists_uniform_fixed_space_bounds H u₀)) {a : Fin n → O} (ha : ∀ i, a i ∈ I) :
    matrix_congruence_condition_3 I (diagonal_transform H Λ g a - exists_uniform_fixed_space_bounds H u₀) := by
  set k := coordinate_list_transform H (Ring.inverse 2) (variable_order H Λ) a
  set k' := coordinate_list_transform H (Ring.inverse 2) (variable_order H Λ).reverse (-a)
  have h1 : matrix_congruence_condition_3 I (k - 1) := coordinate_transform_sub_one_congruent _ ha
  have h2 : matrix_congruence_condition_3 I (k' - 1) := coordinate_transform_sub_one_congruent _ fun i => neg_mem (ha i)
  rw [diagonal_transform, show k * g * k' - exists_uniform_fixed_space_bounds H u₀ = (k - 1) * g * k' + (g - exists_uniform_fixed_space_bounds H u₀) * k' + exists_uniform_fixed_space_bounds H u₀ * (k' - 1) by noncomm_ring]
  exact matrix_congruence_add (matrix_congruence_add (matrix_congruence_mul_right (matrix_congruence_mul_right h1)) (matrix_congruence_mul_right hg)) (matrix_congruence_mul_1 h2)

theorem diagonal_transform_sub_linear (hg : matrix_congruence_condition_3 I (g - exists_uniform_fixed_space_bounds H u₀)) {m : ℕ} {a b : Fin n → O} (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hab : ∀ i, a i - b i ∈ I ^ m) :
    matrix_congruence_condition_3 (I ^ (m + 1)) (diagonal_transform H Λ g a - diagonal_transform H Λ g b - (((variable_order H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum * exists_uniform_fixed_space_bounds H u₀ -
      exists_uniform_fixed_space_bounds H u₀ * ((variable_order H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum)) := by
  set S := ((variable_order H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum
  set mem_level_three_of_related := coordinate_list_transform H (Ring.inverse 2) (variable_order H Λ) a
  set analytic_growth_bound_of_local_estimates := coordinate_list_transform H (Ring.inverse 2) (variable_order H Λ) b
  set ka' := coordinate_list_transform H (Ring.inverse 2) (variable_order H Λ).reverse (-a)
  set kb' := coordinate_list_transform H (Ring.inverse 2) (variable_order H Λ).reverse (-b)
  set t₀ := exists_uniform_fixed_space_bounds H u₀
  have hS : matrix_congruence_condition_3 (I ^ m) S := matrix_congruence_list_sum fun M hM => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
    exact matrix_congruence_smul_of_mem (hab j) _
  have d1 : matrix_congruence_condition_3 (I ^ (m + 1)) (mem_level_three_of_related - analytic_growth_bound_of_local_estimates - S) := coordinate_transform_linear_remainder _ ha hb hab
  have d2 : matrix_congruence_condition_3 (I ^ (m + 1)) (ka' - kb' - -S) := by
    have := coordinate_transform_linear_remainder (h2 := Ring.inverse 2) (H := H) (variable_order H Λ).reverse (a := -a) (b := -b) (fun i => neg_mem (ha i))
      (fun i => neg_mem (hb i)) (fun i => by rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg]; rw [← neg_sub]; exact neg_mem (hab i))
    rwa [sum_ad_sub_eq_neg, List.map_reverse, List.sum_reverse] at this
  have hD : matrix_congruence_condition_3 (I ^ m) (ka' - kb') := by
    rw [show ka' - kb' = (ka' - kb' - -S) + -S by abel]
    exact matrix_congruence_add (matrix_congruence_mono (Ideal.pow_le_pow_right m.le_succ) d2) (by
      rw [← zero_sub]; exact matrix_congruence_sub matrix_congruence_zero hS)
  have h_loc_23462 : matrix_congruence_condition_3 I (ka' - 1) := coordinate_transform_sub_one_congruent _ fun i => neg_mem (ha i)
  have residue_matrix_finset_property : matrix_congruence_condition_3 I (analytic_growth_bound_of_local_estimates - 1) := coordinate_transform_sub_one_congruent _ hb
  rw [diagonal_transform, diagonal_transform]
  rw [show mem_level_three_of_related * g * ka' - analytic_growth_bound_of_local_estimates * g * kb' - (S * t₀ - t₀ * S) = (mem_level_three_of_related - analytic_growth_bound_of_local_estimates - S) * g * ka' + S * (g - t₀) * ka' +
      S * t₀ * (ka' - 1) + (analytic_growth_bound_of_local_estimates - 1) * g * (ka' - kb') + (g - t₀) * (ka' - kb') + t₀ * (ka' - kb' - -S) by noncomm_ring]
  refine matrix_congruence_add (matrix_congruence_add (matrix_congruence_add (matrix_congruence_add (matrix_congruence_add ?_ ?_) ?_) ?_) ?_) (matrix_congruence_mul_1 d2)
  · exact matrix_congruence_mul_right (matrix_congruence_mul_right d1)
  · rw [pow_succ]; exact matrix_congruence_mul_right (matrix_congruence_mul_2 hS hg)
  · rw [pow_succ]; exact matrix_congruence_mul_2 (matrix_congruence_mul_right hS) h_loc_23462
  · rw [pow_succ']; exact matrix_congruence_mul_2 (matrix_congruence_mul_right residue_matrix_finset_property) hD
  · rw [pow_succ']; exact matrix_congruence_mul_2 hg hD

theorem eq_of_opposite_weight {i j : Fin n} (hi : H.wt i ≠ 0) (h : H.wt j + H.wt (op i) = 0) (pri_108 : H.wt i + H.wt (op i) = 0) : j = i :=
  H.one j i (by rw [eq_neg_of_add_eq_zero_left h, eq_neg_of_add_eq_zero_left pri_108]) (by
    rw [eq_neg_of_add_eq_zero_left h, ← eq_neg_of_add_eq_zero_left pri_108]; exact hi)

theorem weight_commutator_entry (pri_108 : ∀ i, H.wt i + H.wt (op i) = 0) {i : Fin n}
    (d : Fin n → O) (h_loc_23611 : i ∈ variable_order H Λ) :
    ((exists_uniform_fixed_space_bounds H u₀⁻¹ * (((variable_order H Λ).map fun j => d j • ad H.L O (Pi.single j 1)).sum * exists_uniform_fixed_space_bounds H u₀ -
      exists_uniform_fixed_space_bounds H u₀ * ((variable_order H Λ).map fun j => d j • ad H.L O (Pi.single j 1)).sum)) * ad H.L O (Pi.single (op i) 1)).trace =
      d i * ((((exi_103 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) * finite_scale_index.scaled_mul_mem_filtration H.L O i (op i)) := by
  classical
  have mul_vec_mem_kernel : H.wt i ≠ 0 := ((mem_variable_order_iff H Λ i).1 h_loc_23611).1
  have e1 : ∀ j, exists_uniform_fixed_space_bounds H u₀⁻¹ * (ad H.L O (Pi.single j 1) * exists_uniform_fixed_space_bounds H u₀) = ((exi_103 u₀⁻¹ (H.wt j) : Oˣ) : O) • ad H.L O (Pi.single j 1) := by
    intro j
    rw [← mul_assoc, torus_mul_ad_basis, smul_mul_assoc, mul_assoc, torus_inv_mul, mul_one]
  have e2 : ∀ j, ((exists_uniform_fixed_space_bounds H u₀⁻¹ * (ad H.L O (Pi.single j 1) * exists_uniform_fixed_space_bounds H u₀ - exists_uniform_fixed_space_bounds H u₀ * ad H.L O (Pi.single j 1))) *
      ad H.L O (Pi.single (op i) 1)).trace = (((exi_103 u₀⁻¹ (H.wt j) : Oˣ) : O) - 1) * finite_scale_index.scaled_mul_mem_filtration H.L O j (op i) := by
    intro j
    rw [mul_sub, e1, ← mul_assoc, torus_inv_mul, one_mul, sub_mul, trace_sub, smul_mul_assoc, trace_smul, trace_ad_mul_ad_eq_scaled_form,
      smul_eq_mul]
    ring
  simp only [variable_order, Finset.sum_map_toList]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, trace_sum]
  rw [Finset.sum_eq_single i]
  · rw [show d i • ad H.L O (Pi.single i 1) * exists_uniform_fixed_space_bounds H u₀ - exists_uniform_fixed_space_bounds H u₀ * (d i • ad H.L O (Pi.single i 1)) =
      d i • (ad H.L O (Pi.single i 1) * exists_uniform_fixed_space_bounds H u₀ - exists_uniform_fixed_space_bounds H u₀ * ad H.L O (Pi.single i 1)) by
        rw [smul_sub, smul_mul_assoc, mul_smul_comm], mul_smul_comm, smul_mul_assoc, trace_smul, e2, smul_eq_mul]
  · intro j _ hj
    rw [show d j • ad H.L O (Pi.single j 1) * exists_uniform_fixed_space_bounds H u₀ - exists_uniform_fixed_space_bounds H u₀ * (d j • ad H.L O (Pi.single j 1)) =
      d j • (ad H.L O (Pi.single j 1) * exists_uniform_fixed_space_bounds H u₀ - exists_uniform_fixed_space_bounds H u₀ * ad H.L O (Pi.single j 1)) by
        rw [smul_sub, smul_mul_assoc, mul_smul_comm], mul_smul_comm, smul_mul_assoc, trace_smul, e2, smul_eq_mul,
      pairing_eq_zero_of_weight_sum_ne_zero_2 (fun h => hj (eq_of_opposite_weight mul_vec_mem_kernel h (pri_108 i))), mul_zero, mul_zero]
  · intro h; exact absurd (by simpa using (mem_variable_order_iff H Λ i).1 h_loc_23611) h
end h_arg_5659

section h_arg_5424
open finite_scale_index.L finite_scale_index.growth_subalgebra.MatrixIdeal
variable {H : WeightedLieBasis n l} {Λ : IntegralLieBracketBasis l} {u₀ : Fin l → Oˣ} {g : transform_compatible n O} {op : Fin n → Fin n} {I : Ideal O}

theorem diagonal_lift_of_unit_difference [IsAdicComplete I O] (pri_108 : ∀ i, H.wt i + H.wt (op i) = 0)
    (hκ : ∀ i, H.wt i ≠ 0 → IsUnit (finite_scale_index.scaled_mul_mem_filtration H.L O i (op i)))
    (hχ : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (((exi_103 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1))
    (hg : matrix_congruence_condition_3 I (g - exists_uniform_fixed_space_bounds H u₀)) :
    ∃ L : Fin n → O, (∀ i, L i ∈ I) ∧ ∀ i ∈ variable_order H Λ,
      ((exists_uniform_fixed_space_bounds H u₀⁻¹ * diagonal_transform H Λ g L - 1) * ad H.L O (Pi.single (op i) 1)).trace = 0 := by
  classical
  have hz : ∀ M : transform_compatible n O, exists_uniform_fixed_space_bounds H u₀⁻¹ * M - 1 = exists_uniform_fixed_space_bounds H u₀⁻¹ * (M - exists_uniform_fixed_space_bounds H u₀) := fun M => by rw [mul_sub, torus_inv_mul]
  have h_mem_1697 : ∀ a : Fin n → O, (∀ i, a i ∈ I) → ∀ i, transform_coordinates_1 H Λ u₀ g op a i ∈ I := by
    intro a ha i
    simp only [transform_coordinates_1]
    split_ifs with hi
    · refine I.sub_mem (ha i) (I.mul_mem_left _ (I.mul_mem_left _ ?_))
      rw [hz]
      exact trace_mem_of_matrix_congruence (matrix_congruence_mul_right (matrix_congruence_mul_1 (diagonal_transform_congruent hg ha)))
    · exact I.zero_mem
  have hco_100 : ∀ (m : ℕ) (a b : Fin n → O), (∀ i, a i ∈ I) → (∀ i, b i ∈ I) → (∀ i, a i - b i ∈ I ^ m) →
      ∀ i, transform_coordinates_1 H Λ u₀ g op a i - transform_coordinates_1 H Λ u₀ g op b i ∈ I ^ (m + 1) := by
    intro m a b ha hb hab i
    simp only [transform_coordinates_1]
    split_ifs with hi
    · have hR := diagonal_transform_sub_linear (Λ := Λ) hg ha hb hab
      have coefficient_linear_map_3 := weight_commutator_entry (Λ := Λ) (u₀ := u₀) pri_108 (fun j => a j - b j) ((mem_variable_order_iff H Λ i).2 hi)
      beta_reduce at coefficient_linear_map_3
      have hr := trace_mem_of_matrix_congruence (matrix_congruence_mul_right (N := ad H.L O (Pi.single (op i) 1)) (matrix_congruence_mul_1 (M := exists_uniform_fixed_space_bounds H u₀⁻¹) hR))
      set χ := ((exi_103 u₀⁻¹ (H.wt i) : Oˣ) : O)
      set κ := finite_scale_index.scaled_mul_mem_filtration H.L O i (op i)
      have key : matrix_coordinate H u₀ op (diagonal_transform H Λ g a) i - matrix_coordinate H u₀ op (diagonal_transform H Λ g b) i = Ring.inverse κ *
          (((exists_uniform_fixed_space_bounds H u₀⁻¹ * (diagonal_transform H Λ g a - diagonal_transform H Λ g b - (((variable_order H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum * exists_uniform_fixed_space_bounds H u₀ -
            exists_uniform_fixed_space_bounds H u₀ * ((variable_order H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum))) * ad H.L O (Pi.single (op i) 1)).trace +
            (a i - b i) * ((χ - 1) * κ)) := by
        rw [← coefficient_linear_map_3]
        simp only [matrix_coordinate, mul_sub, sub_mul, trace_sub]
        ring
      have e : a i - Ring.inverse (χ - 1) * matrix_coordinate H u₀ op (diagonal_transform H Λ g a) i -
          (b i - Ring.inverse (χ - 1) * matrix_coordinate H u₀ op (diagonal_transform H Λ g b) i) =
          -(Ring.inverse (χ - 1) * Ring.inverse κ) * ((exists_uniform_fixed_space_bounds H u₀⁻¹ * (diagonal_transform H Λ g a - diagonal_transform H Λ g b -
            (((variable_order H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum * exists_uniform_fixed_space_bounds H u₀ -
            exists_uniform_fixed_space_bounds H u₀ * ((variable_order H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum))) * ad H.L O (Pi.single (op i) 1)).trace +
          (a i - b i) * (1 - (Ring.inverse (χ - 1) * (χ - 1)) * (Ring.inverse κ * κ)) := by
        linear_combination (-Ring.inverse (χ - 1)) * key
      rw [e, Ring.inverse_mul_cancel _ (hχ i hi.1 hi.2), Ring.inverse_mul_cancel _ (hκ i hi.1), mul_one, sub_self, mul_zero, add_zero]
      exact Ideal.mul_mem_left _ _ hr
    · simp
  obtain ⟨L, hL, hfix⟩ := transform_congr_ideal_pow I (transform_coordinates_1 H Λ u₀ g op) h_mem_1697 hco_100
  refine ⟨L, hL, fun i hi => ?_⟩
  have hi' := (mem_variable_order_iff H Λ i).1 hi
  have h0 := congrFun hfix i
  simp only [transform_coordinates_1, hi', ne_eq, not_false_eq_true, and_self, if_true, sub_eq_self] at h0
  have h1 : matrix_coordinate H u₀ op (diagonal_transform H Λ g L) i = 0 := by
    have := congrArg ((((exi_103 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) * ·) h0
    simpa only [mul_zero, ← mul_assoc, Ring.mul_inverse_cancel _ (hχ i hi'.1 hi'.2), one_mul] using this
  have h2 := congrArg (finite_scale_index.scaled_mul_mem_filtration H.L O i (op i) * ·) h1
  simpa only [matrix_coordinate, mul_zero, ← mul_assoc, Ring.mul_inverse_cancel _ (hκ i hi'.1), one_mul] using h2
end h_arg_5424

section h_arg_12058
open finite_scale_index.L finite_scale_index.growth_subalgebra.MatrixIdeal
variable {H : WeightedLieBasis n l} {Λ : IntegralLieBracketBasis l} {I : Ideal O}

theorem exists_weight_pairing_coordinates (σ : Std H) : ∃ tendsto_padic_of_pow_dvd_sub : Fin n → Fin l → ℤ, ∀ j, H.wt j = 0 → ∀ a, H.L.c j a a = H.wt a ⬝ᵥ tendsto_padic_of_pow_dvd_sub j := by
  choose b hb using σ.base.1
  refine ⟨fun j k => H.L.c j (b k) (b k), fun j hj a => ?_⟩
  obtain ⟨t, ht⟩ := σ.polynomial_expression_bound_map_of_monomials (y := (Pi.single j 1 : complex_coordinate_condition n ℝ)) (fun i hi => by
    rw [Pi.single_apply, if_neg (fun e : i = j => hi (by rw [e]; exact hj))])
  have hd : ∀ a, ((H.L.c j a a : ℤ) : ℝ) = ∑ k, (H.wt a k : ℝ) * t k := fun a => by
    have := congrFun (congrFun ht a) a
    rw [coeff_derivative_recurrence, Matrix.map_apply] at this
    rw [this]; simp [coefficient_bound_of_algebraic_independence, dotProduct]
  have exists_spanning_coordinates : ∀ k, t k = ((H.L.c j (b k) (b k) : ℤ) : ℝ) := fun k => by
    rw [hd, hb]; simp [Pi.single_apply]
  apply Int.cast_injective (α := ℝ)
  rw [hd]; simp [dotProduct, exists_spanning_coordinates]

theorem zpow_sub_linear_mem_sq {J : Ideal O} {τ : O} (hτ : τ ∈ J) (v : Oˣ) (wed_100 : (v : O) = 1 + τ) (z : ℤ) :
    ((v ^ z : Oˣ) : O) - (1 + (z : O) * τ) ∈ J * J := by
  have hB : ((v⁻¹ : Oˣ) : O) * (1 + τ) = 1 := by rw [← wed_100, Units.inv_mul]
  have submodule_independence : ((v⁻¹ : Oˣ) : O) - (1 - τ) = ((v⁻¹ : Oˣ) : O) * (τ * τ) := by linear_combination (1 - τ) * hB
  have h_mem_1613 : τ * τ ∈ J * J := Ideal.mul_mem_mul hτ hτ
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [_root_.zpow_add_one, Units.val_mul, wed_100]
    convert_to (((v ^ (k : ℤ) : Oˣ) : O) - (1 + ((k : ℤ) : O) * τ)) * (1 + τ) + ((k : ℤ) : O) * (τ * τ) ∈ J * J using 1
    · push_cast; ring
    exact add_mem (Ideal.mul_mem_right _ _ ih) (Ideal.mul_mem_left _ _ h_mem_1613)
  | pred k ih =>
    rw [_root_.zpow_sub_one, Units.val_mul]
    convert_to (((v ^ (-(k : ℤ)) : Oˣ) : O) - (1 + ((-(k : ℤ) : ℤ) : O) * τ)) * ((v⁻¹ : Oˣ) : O) +
      (1 - (k : O) * τ) * (((v⁻¹ : Oˣ) : O) - (1 - τ)) + (k : O) * (τ * τ) ∈ J * J using 1
    · push_cast; ring
    rw [submodule_independence]
    exact add_mem (add_mem (Ideal.mul_mem_right _ _ ih) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ h_mem_1613)))
      (Ideal.mul_mem_left _ _ h_mem_1613)

theorem character_sub_linear_mem_sq {J : Ideal O} {τ : Fin l → O} (hτ : ∀ k, τ k ∈ J) (v : Fin l → Oˣ) (wed_100 : ∀ k, (v k : O) = 1 + τ k)
    (z : Fin l → ℤ) : ((exi_103 v z : Oˣ) : O) - (1 + ∑ k, (z k : O) * τ k) ∈ J * J := by
  classical
  have : ∀ s : Finset (Fin l), ((∏ k ∈ s, v k ^ z k : Oˣ) : O) - (1 + ∑ k ∈ s, (z k : O) * τ k) ∈ J * J := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk, Units.val_mul]
      have hb : ∑ k ∈ s, (z k : O) * τ k ∈ J := Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hτ k)
      convert_to (((v k ^ z k : Oˣ) : O) - (1 + (z k : O) * τ k)) * ((∏ k ∈ s, v k ^ z k : Oˣ) : O) +
        (1 + (z k : O) * τ k) * (((∏ k ∈ s, v k ^ z k : Oˣ) : O) - (1 + ∑ k ∈ s, (z k : O) * τ k)) +
        ((z k : O) * τ k) * (∑ k ∈ s, (z k : O) * τ k) ∈ J * J using 1
      · ring
      exact add_mem (add_mem (Ideal.mul_mem_right _ _ (zpow_sub_linear_mem_sq (hτ k) (v k) (wed_100 k) (z k))) (Ideal.mul_mem_left _ _ ih))
        (Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (hτ k)) hb)
  exact this Finset.univ

theorem torus_sub_one_eq_diagonal (v : Fin l → Oˣ) : exists_uniform_fixed_space_bounds H v - 1 = diagonal fun a => ((exi_103 v (H.wt a) : Oˣ) : O) - 1 := by
  rw [exists_uniform_fixed_space_bounds, ← diagonal_one, diagonal_sub]

theorem trace_ad_opposite_weight {op : Fin n → Fin n} (pri_108 : ∀ i, H.wt i + H.wt (op i) = 0) {i : Fin n} (hi : H.wt i ≠ 0) (w : complex_coordinate_condition n O) :
    (ad H.L O w * ad H.L O (Pi.single (op i) 1)).trace = w i * finite_scale_index.scaled_mul_mem_filtration H.L O i (op i) := by
  classical
  rw [adjoint_matrix_eq, Finset.sum_mul, trace_sum, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, trace_smul, trace_ad_mul_ad_eq_scaled_form, smul_eq_mul]
  · intro j _ hj
    rw [smul_mul_assoc, trace_smul, trace_ad_mul_ad_eq_scaled_form, pairing_eq_zero_of_weight_sum_ne_zero_2 (fun h => hj (eq_of_opposite_weight hi h (pri_108 i))), smul_zero]
  · simp

theorem adic_lift_of_separated_weights [IsAdicComplete I O] (γ : SeparatedWeightBounds H O) {op : Fin n → Fin n} (pri_108 : ∀ i, H.wt i + H.wt (op i) = 0)
    (hκ : ∀ i, H.wt i ≠ 0 → IsUnit (finite_scale_index.scaled_mul_mem_filtration H.L O i (op i))) {u₀ : Fin l → Oˣ} {M : transform_compatible n O}
    (hM : M ∈ G H Λ (⊤ : Subring O))
    (trace_bound_of_entry_bounds : ∀ i ∈ variable_order H Λ, ((exists_uniform_fixed_space_bounds H u₀⁻¹ * M - 1) * ad H.L O (Pi.single (op i) 1)).trace = 0)
    {m : ℕ} {u₁ : Fin l → Oˣ} (h1 : matrix_congruence_condition_3 I (exists_uniform_fixed_space_bounds H u₁ - exists_uniform_fixed_space_bounds H u₀)) (h2 : matrix_congruence_condition_3 (I ^ (m + 1)) (M - exists_uniform_fixed_space_bounds H u₁)) :
    ∃ finite_index_system_data : Fin l → Oˣ, matrix_congruence_condition_3 I (exists_uniform_fixed_space_bounds H finite_index_system_data - exists_uniform_fixed_space_bounds H u₀) ∧ matrix_congruence_condition_3 (I ^ (m + 1 + 1)) (M - exists_uniform_fixed_space_bounds H finite_index_system_data) := by
  classical
  set J := I ^ (m + 1) with blo_104
  have hJI : J ≤ I := Ideal.pow_le_self (Nat.succ_ne_zero m)
  have h_le_2654 : J * J ≤ I ^ (m + 1 + 1) := by rw [blo_104, ← pow_add]; exact Ideal.pow_le_pow_right (by omega)
  set N := exists_uniform_fixed_space_bounds H u₁⁻¹ * M with hN
  set Y := N - 1 with h_loc_21456
  have hMN : M = exists_uniform_fixed_space_bounds H u₁ * N := by rw [hN, ← mul_assoc, germ_inverse_identities, one_mul]
  have h_loc_9699 : N = 1 + Y := by rw [h_loc_21456]; abel
  have h_loc_18399 : N ∈ G H Λ (⊤ : Subring O) := mul_mem (mem_group_of_mem_torus (unit_parameter_mem_torus _)) hM
  have hY : matrix_congruence_condition_3 J Y := by
    rw [show Y = exists_uniform_fixed_space_bounds H u₁⁻¹ * (M - exists_uniform_fixed_space_bounds H u₁) by rw [h_loc_21456, hN, mul_sub, torus_inv_mul]]
    exact matrix_congruence_mul_1 h2
  have h_loc_10250 : SurjectiveParabolicLieEndomorphism H.L N := parabolic_lie_automorphism_of_mem γ.toPairedRepresentationBounds h_loc_18399
  have hd : ∀ j, matrix_congruence_condition_3 (J * J) (ad H.L O (Y *ᵥ Pi.single j 1) - (Y * ad H.L O (Pi.single j 1) - ad H.L O (Pi.single j 1) * Y)) := by
    intro j
    have hN1 := h_loc_10250 (Pi.single j 1)
    rw [h_loc_9699, add_mulVec, one_mulVec, ad_add_3] at hN1
    rw [show ad H.L O (Y *ᵥ Pi.single j 1) - (Y * ad H.L O (Pi.single j 1) - ad H.L O (Pi.single j 1) * Y) =
      -((1 + Y) * ad H.L O (Pi.single j 1) - (ad H.L O (Pi.single j 1) + ad H.L O (Y *ᵥ Pi.single j 1)) * (1 + Y)) -
        ad H.L O (Y *ᵥ Pi.single j 1) * Y by noncomm_ring, hN1, sub_self, neg_zero, zero_sub, ← zero_sub]
    exact matrix_congruence_sub matrix_congruence_zero (matrix_congruence_mul_2 (matrix_congruence_ad (matrix_congruence_mul_vec hY _)) hY)
  obtain ⟨w, hw, h_le_5722⟩ := exists_ideal_vector_of_trace γ.toPairedRepresentationBounds hY hd
  have h_loc_6953 : matrix_congruence_condition_3 (I ^ (m + 1 + 1)) (Y - ad H.L O w) := matrix_congruence_mono h_le_2654 h_le_5722
  have exists_normalized_moment_derivative : matrix_congruence_condition_3 I (exists_uniform_fixed_space_bounds H (u₀⁻¹ * u₁) - 1) := by
    rw [show exists_uniform_fixed_space_bounds H (u₀⁻¹ * u₁) - 1 = exists_uniform_fixed_space_bounds H u₀⁻¹ * (exists_uniform_fixed_space_bounds H u₁ - exists_uniform_fixed_space_bounds H u₀) by rw [mul_sub, torus_inv_mul, germ_map_mul_1]]
    exact matrix_congruence_mul_1 h1
  have hwr : ∀ i, H.wt i ≠ 0 → w i ∈ I ^ (m + 1 + 1) := by
    intro i hi
    have h_le_3769 : H.wt (op i) ≠ 0 := fun e => hi (by simpa [e] using pri_108 i)
    by_cases hΛ : H.wt i ∈ Λ
    · have h0 := trace_bound_of_entry_bounds i ((mem_variable_order_iff H Λ i).2 ⟨hi, hΛ⟩)
      set E := ad H.L O (Pi.single (op i) 1)
      have e1 : exists_uniform_fixed_space_bounds H u₀⁻¹ * M - 1 = (exists_uniform_fixed_space_bounds H (u₀⁻¹ * u₁) - 1) + (exists_uniform_fixed_space_bounds H (u₀⁻¹ * u₁) - 1) * Y + (Y - ad H.L O w) + ad H.L O w := by
        rw [hMN, h_loc_9699, ← germ_map_mul_1]; noncomm_ring
      rw [e1, add_mul, add_mul, add_mul, trace_add, trace_add, trace_add, trace_ad_opposite_weight pri_108 hi] at h0
      rw [torus_sub_one_eq_diagonal (H := H) (u₀⁻¹ * u₁), trace_diagonal_mul_ad_eq_zero h_le_3769, zero_add] at h0
      rw [← torus_sub_one_eq_diagonal (H := H) (u₀⁻¹ * u₁)] at h0
      have hx : w i * finite_scale_index.scaled_mul_mem_filtration H.L O i (op i) ∈ I ^ (m + 1 + 1) := by
        rw [show w i * finite_scale_index.scaled_mul_mem_filtration H.L O i (op i) = -(((exists_uniform_fixed_space_bounds H (u₀⁻¹ * u₁) - 1) * Y * E).trace + ((Y - ad H.L O w) * E).trace) by
          linear_combination h0]
        refine neg_mem (add_mem ?_ (trace_mem_of_matrix_congruence (matrix_congruence_mul_right h_loc_6953)))
        rw [show m + 1 + 1 = 1 + (m + 1) by omega, pow_add, pow_one]
        exact trace_mem_of_matrix_congruence (matrix_congruence_mul_right (matrix_congruence_mul_2 exists_normalized_moment_derivative hY))
      rw [show w i = w i * finite_scale_index.scaled_mul_mem_filtration H.L O i (op i) * Ring.inverse (finite_scale_index.scaled_mul_mem_filtration H.L O i (op i)) by
        rw [mul_assoc, Ring.mul_inverse_cancel _ (hκ i hi), mul_one]]
      exact Ideal.mul_mem_right _ _ hx
    · obtain ⟨mm, ν, cr⟩ := γ.exists_uniformization_lattice.homogeneous_triple_comparison hi (pri_108 i)
      obtain ⟨a, ha⟩ := mid cr
      have hwa : H.wt a = H.wt i + H.wt (op i) := H.transfer_invariant_valuation_predicate i (op i) a ha
      have h_loc_20222 : Y ∈ HomogeneousMonomialCircuit H O Λ := sub_mem (mem_homogeneous_monomial_circuit_1 h_loc_18399) (by rw [← diagonal_one]; exact diagonal_mem_circuit_of_zero_mem (zero_mem Λ) _)
      have h_loc_20638 : Y a (op i) = 0 := h_loc_20222 a (op i) (by rw [hwa, add_sub_cancel_right]; exact hΛ)
      have h_loc_12058 : ad H.L O w a (op i) = w i * (H.L.c i a (op i) : O) := by
        rw [ad_apply_eq_sum_2, Finset.sum_eq_single i]
        · intro k _ hk
          have : H.L.c k a (op i) = 0 := by
            by_contra hc
            have e := H.transfer_invariant_valuation_predicate k (op i) a hc
            rw [hwa] at e
            exact hk (H.one k i (add_right_cancel e).symm (by rw [(add_right_cancel e).symm]; exact hi))
          rw [this, Int.cast_zero, mul_zero]
        · simp
      have hx := h_loc_6953 a (op i)
      rw [Matrix.sub_apply, h_loc_20638, h_loc_12058, zero_sub] at hx
      have hu := γ.str i a (op i) ha
      rw [show w i = -(-(w i * (H.L.c i a (op i) : O))) * Ring.inverse ((H.L.c i a (op i) : ℤ) : O) by
        rw [neg_neg, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]]
      exact Ideal.mul_mem_right _ _ (neg_mem hx)
  obtain ⟨tendsto_padic_of_pow_dvd_sub, h_loc_7232⟩ := exists_weight_pairing_coordinates γ.exists_uniformization_lattice
  set exists_compatible_valuation_family : complex_coordinate_condition n O := fun j => if H.wt j = 0 then w j else 0 with h_loc_7383
  have h_loc_15470 : vector_congruent_zero J exists_compatible_valuation_family := fun j => by
    simp only [h_loc_7383]; split_ifs
    · exact hw j
    · exact J.zero_mem
  have h_le_8681 : vector_congruent_zero (I ^ (m + 1 + 1)) (w - exists_compatible_valuation_family) := fun j => by
    simp only [h_loc_7383, Pi.sub_apply]; split_ifs with hj
    · rw [sub_self]; exact zero_mem _
    · rw [sub_zero]; exact hwr j hj
  set τ : Fin l → O := fun k => ∑ j, exists_compatible_valuation_family j * (tendsto_padic_of_pow_dvd_sub j k : O) with h_arg_5288
  have hτ : ∀ k, τ k ∈ J := fun k => Ideal.sum_mem _ fun j _ => J.mul_mem_right _ (h_loc_15470 j)
  have eventually_det_norm_controls_sum : ad H.L O exists_compatible_valuation_family = diagonal fun a => ∑ k, (H.wt a k : O) * τ k := by
    ext a b
    rw [ad_apply_eq_sum_2, diagonal_apply]
    split_ifs with hab
    · subst hab
      have : ∀ j, exists_compatible_valuation_family j * (H.L.c j a a : O) = ∑ k, (H.wt a k : O) * (exists_compatible_valuation_family j * (tendsto_padic_of_pow_dvd_sub j k : O)) := fun j => by
        by_cases hj : H.wt j = 0
        · rw [h_loc_7232 j hj a]; simp only [dotProduct]; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        · simp [h_loc_7383, hj]
      rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_comm]
      simp only [h_arg_5288, Finset.mul_sum]
    · refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : H.wt j = 0
      · rw [structure_constant_eq_zero_of_weight_zero hj hab, Int.cast_zero, mul_zero]
      · simp [h_loc_7383, hj]
  have h_loc_2086 : I ≤ (⊥ : Ideal O).jacobson := IsAdicComplete.le_jacobson_bot I
  let v : Fin l → Oˣ := fun k => (Ideal.mem_jacobson_bot.1 (h_loc_2086 (hJI (hτ k))) 1).unit
  have wed_100 : ∀ k, (v k : O) = 1 + τ k := fun k => by simp [v, add_comm]
  have even_theta_relations_of_arithmetic_data : matrix_congruence_condition_3 (J * J) (exists_uniform_fixed_space_bounds H v - (1 + ad H.L O exists_compatible_valuation_family)) := by
    rw [eventually_det_norm_controls_sum, ← diagonal_one, diagonal_add, exists_uniform_fixed_space_bounds, diagonal_sub]
    intro a b
    rw [diagonal_apply]
    split_ifs with hab
    · exact character_sub_linear_mem_sq hτ v wed_100 (H.wt a)
    · exact (J * J).zero_mem
  refine ⟨u₁ * v, ?_, ?_⟩
  · rw [← germ_map_mul_1, show exists_uniform_fixed_space_bounds H u₁ * exists_uniform_fixed_space_bounds H v - exists_uniform_fixed_space_bounds H u₀ = exists_uniform_fixed_space_bounds H u₁ * ((exists_uniform_fixed_space_bounds H v - (1 + ad H.L O exists_compatible_valuation_family)) + ad H.L O exists_compatible_valuation_family) + (exists_uniform_fixed_space_bounds H u₁ - exists_uniform_fixed_space_bounds H u₀) by
      noncomm_ring]
    exact matrix_congruence_add (matrix_congruence_mul_1 (matrix_congruence_add (matrix_congruence_mono (le_trans Ideal.mul_le_right hJI) even_theta_relations_of_arithmetic_data)
      (matrix_congruence_mono hJI (matrix_congruence_ad h_loc_15470)))) h1
  · rw [← germ_map_mul_1, hMN, h_loc_9699]
    rw [show exists_uniform_fixed_space_bounds H u₁ * (1 + Y) - exists_uniform_fixed_space_bounds H u₁ * exists_uniform_fixed_space_bounds H v = exists_uniform_fixed_space_bounds H u₁ * ((Y - ad H.L O w) + ad H.L O (w - exists_compatible_valuation_family) - (exists_uniform_fixed_space_bounds H v - (1 + ad H.L O exists_compatible_valuation_family))) by
      rw [ad_sub_1]; noncomm_ring]
    exact matrix_congruence_mul_1 (matrix_congruence_sub (matrix_congruence_add h_loc_6953 (matrix_congruence_ad h_le_8681)) (matrix_congruence_mono h_le_2654 even_theta_relations_of_arithmetic_data))
end h_arg_12058

section h_arg_12629
open finite_scale_index.L finite_scale_index.growth_subalgebra.MatrixIdeal
variable {H : WeightedLieBasis n l} {Λ : IntegralLieBracketBasis l} {I : Ideal O}

theorem torus_congruence_lift [IsAdicComplete I O] (γ : SeparatedWeightBounds H O) {op : Fin n → Fin n} (pri_108 : ∀ i, H.wt i + H.wt (op i) = 0)
    (hκ : ∀ i, H.wt i ≠ 0 → IsUnit (finite_scale_index.scaled_mul_mem_filtration H.L O i (op i))) (t₀ : transform_compatible n O) (ht₀ : t₀ ∈ T H (⊤ : Subring O))
    (hreg : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) (g : transform_compatible n O) (h_le_7478 : g ∈ G H Λ (⊤ : Subring O))
    (hcg : coordinate_integrality_condition_1 I g t₀) : ∃ k ∈ G H Λ (⊤ : Subring O), ∃ t ∈ T H (⊤ : Subring O), coordinate_integrality_condition_1 I k 1 ∧ k * g = t * k := by
  classical
  obtain ⟨u₀, -, rfl⟩ := mem_coordinate_space_iff.1 ht₀
  have hχ : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (((exi_103 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) := by
    intro i hi hΛ
    have h := hreg i hi hΛ
    simp only [exists_uniform_fixed_space_bounds, diagonal_apply_eq] at h
    have e : ((exi_103 u₀⁻¹ (H.wt i) : Oˣ) : O) * ((exi_103 u₀ (H.wt i) : Oˣ) : O) = 1 := by
      rw [← Units.val_mul, ← unit_pairing_mul_left, inv_mul_cancel]; simp [exi_103]
    rw [show ((exi_103 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1 = -(((exi_103 u₀⁻¹ (H.wt i) : Oˣ) : O) * (((exi_103 u₀ (H.wt i) : Oˣ) : O) - 1)) by
      linear_combination e]
    exact ((Units.isUnit _).mul h).neg
  have hg : matrix_congruence_condition_3 I (g - exists_uniform_fixed_space_bounds H u₀) := hcg
  obtain ⟨L, hL, trace_bound_of_entry_bounds⟩ := diagonal_lift_of_unit_difference (Λ := Λ) pri_108 hκ hχ hg
  have hsL : ∀ i ∈ variable_order H Λ, H.wt i ≠ 0 ∧ H.wt i ∈ Λ := fun i hi => (mem_variable_order_iff H Λ i).1 hi
  have h_loc_21357 : ∀ i ∈ (variable_order H Λ).reverse, H.wt i ≠ 0 ∧ H.wt i ∈ Λ := fun i hi => hsL i (List.mem_reverse.1 hi)
  set k := coordinate_list_transform H (Ring.inverse 2) (variable_order H Λ) L
  set k' := coordinate_list_transform H (Ring.inverse 2) (variable_order H Λ).reverse (-L)
  have h_le_515 : k * k' = 1 := coordinate_list_transform_reverse_neg γ.toPairedRepresentationBounds _ (fun i hi => (hsL i hi).1) L
  have h_le_1461 : k' * k = 1 := by
    have := coordinate_list_transform_reverse_neg γ.toPairedRepresentationBounds (variable_order H Λ).reverse (fun i hi => (h_loc_21357 i hi).1) (-L)
    rwa [List.reverse_reverse, neg_neg] at this
  have hM : diagonal_transform H Λ g L ∈ G H Λ (⊤ : Subring O) := mul_mem (mul_mem (coordinate_transform_mem_group _ hsL L) h_le_7478) (coordinate_transform_mem_group _ h_loc_21357 (-L))
  have exists_residue_derivation_bounds : ∀ m : ℕ, ∃ u₁ : Fin l → Oˣ, matrix_congruence_condition_3 I (exists_uniform_fixed_space_bounds H u₁ - exists_uniform_fixed_space_bounds H u₀) ∧ matrix_congruence_condition_3 (I ^ (m + 1)) (diagonal_transform H Λ g L - exists_uniform_fixed_space_bounds H u₁) := by
    intro m
    induction m with
    | zero => exact ⟨u₀, by rw [sub_self]; exact matrix_congruence_zero, by rw [zero_add, pow_one]; exact diagonal_transform_congruent hg hL⟩
    | succ m ih =>
      obtain ⟨u₁, h1, h2⟩ := ih
      exact adic_lift_of_separated_weights γ pri_108 hκ hM trace_bound_of_entry_bounds h1 h2
  have orbit_height : ∀ (J : Ideal O) (x z : O), x ≡ z [SMOD (J • ⊤ : Submodule O O)] ↔ x - z ∈ J := by
    intro J x z
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hoff : ∀ a b, a ≠ b → diagonal_transform H Λ g L a b = 0 := by
    intro a b hab
    refine IsHausdorff.haus' (I := I) _ fun m => (orbit_height _ _ _).2 ?_
    obtain ⟨u₁, -, h2⟩ := exists_residue_derivation_bounds m
    have := h2 a b
    rw [Matrix.sub_apply, exists_uniform_fixed_space_bounds, diagonal_apply_ne _ hab, sub_zero] at this
    rw [sub_zero]
    exact Ideal.pow_le_pow_right m.le_succ this
  have h_loc_14898 : diagonal_transform H Λ g L = diagonal fun a => diagonal_transform H Λ g L a a := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · rw [diagonal_apply_ne _ hab, hoff a b hab]
  obtain ⟨M', -, hMM'⟩ := exists_right_inverse_mem γ.toPairedRepresentationBounds hM
  have h_loc_20222 : diagonal_transform H Λ g L ∈ HomogeneousMonomialCircuit H O {0} := by rw [h_loc_14898]; exact diagonal_mem_circuit_of_zero_mem (Set.mem_singleton 0) _
  have h_loc_11725 : diagonal_transform H Λ g L ∈ T H (⊤ : Subring O) := γ.tor (parabolic_lie_automorphism_of_mem γ.toPairedRepresentationBounds hM) hMM' h_loc_20222 fun _ => Subring.mem_top _
  refine ⟨k, coordinate_transform_mem_group _ hsL L, _, h_loc_11725, fun i j => coordinate_transform_sub_one_congruent _ hL i j, ?_⟩
  rw [diagonal_transform, mul_assoc, h_le_1461, mul_one]
end h_arg_12629

open finite_scale_index.L finite_scale_index.growth_subalgebra.MatrixIdeal in
theorem number_field_abs_bound_holds : independent_multiples_small_span_bound := by
  intro n l H σ
  obtain ⟨c₀, hc₀⟩ := auxiliary_family_mono σ
  choose op pri_108 h_loc_23798 using σ.adj_100
  have h_loc_19227 : ∀ i, finite_scale_index.scaled_mul_mem_filtration H.L ℤ i (op i) ≠ 0 := fun i h => h_loc_23798 i (by
    have : finite_scale_index.scaled_mul_mem_filtration H.L ℝ i (op i) = ((finite_scale_index.scaled_mul_mem_filtration H.L ℤ i (op i) : ℤ) : ℝ) := by simp [finite_scale_index.scaled_mul_mem_filtration]
    rw [this, h, Int.cast_zero])
  obtain ⟨c1, hc1⟩ := Finite.exists_le fun i : Fin n => (finite_scale_index.scaled_mul_mem_filtration H.L ℤ i (op i)).natAbs
  refine ⟨c₀ + c1 + 2, by omega, fun Λ O _ I _ _ ok => ?_⟩
  have hu : IsUnit (((c₀ + c1 + 2).factorial : ℕ) : O) := ok.unit'
  have γ : SeparatedWeightBounds H O := hc₀ _ (by omega) O hu
  have hκ : ∀ i, H.wt i ≠ 0 → IsUnit (finite_scale_index.scaled_mul_mem_filtration H.L O i (op i)) := fun i _ => by
    have : finite_scale_index.scaled_mul_mem_filtration H.L O i (op i) = ((finite_scale_index.scaled_mul_mem_filtration H.L ℤ i (op i) : ℤ) : O) := by simp [finite_scale_index.scaled_mul_mem_filtration]
    rw [this]
    exact abs_val_eq_one_of_valuation_eq_one hu (h_loc_19227 i) ((hc1 i).trans (by omega))
  refine ⟨fun t₀ ht₀ hreg g hg hcg => torus_congruence_lift γ pri_108 hκ t₀ ht₀ hreg g hg hcg, fun y₀ y hy0 hu' hy => ?_⟩
  exact exists_integral_congruence_correction I (Ring.mul_inverse_cancel _ γ.two) y₀ y hy0 hu' hy

end finite_scale_index.growth_subalgebra
