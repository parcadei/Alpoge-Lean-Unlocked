import P.BoundedLatticePairs_M44329
import P.ExistsBoundedCounterexampleCondition_M38803
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.binary_lie_comparison_property
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R] {Λ : IntegralLieBracketBasis l} {A : Subring R} {Ψ h_loc_7724 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : transform_compatible n R}

open IsLocalRing
variable {s : List (Fin n)} {a b y z : complex_coordinate_condition n R}
theorem map_eq_zero_of_condition (s : List (Fin n)) : F H s (0 : complex_coordinate_condition n R) = 1 := by simp [F, root_element_zero]
theorem not_mem_successor_transport {S : Set (Fin l → ℤ)} {k : ℕ} {v} (h : v ∉ arithmetic_function_family_of_intertwining S ν k) : v ∉ arithmetic_function_family_of_intertwining S ν (k + 1) := fun c => h ⟨c.1, by have := c.2; omega⟩
theorem filter_zero_terms (p : Fin n → Bool) (h : ∀ i ∈ s, p i = false → a i = 0) : F H (s.filter p) a = F H s a := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    have := ih fun j q => h j (List.mem_cons_of_mem _ q)
    simp only [F] at this ⊢
    cases e : p i
    · rw [List.filter_cons_of_neg (by simp [e]), this, List.map_cons, List.prod_cons, h i List.mem_cons_self e, root_element_zero, one_mul]
    · rw [List.filter_cons_of_pos e, List.map_cons, List.prod_cons, this, List.map_cons, List.prod_cons]
theorem map_coordinate_matrix_3 {R' : Type} [CommRing R'] (φ : R →+* R') (h : IsUnit (2 : R)) (s) (a : complex_coordinate_condition n R) :
    φ.mapMatrix (F H s a) = F H s fun i => φ (a i) := by
  rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => map_matrix_generator _ h i _)
variable (A) in
structure FilteredRationalSection (ρ : R → R) : Prop where
  sub : ∀ z, ρ z - z ∈ A
  eq : ∀ z z', z - z' ∈ A → ρ z = ρ z'
  zero : ρ 0 = 0
theorem valuation_bound_of_derivation_stability (A : Subring R) : ∃ ρ, FilteredRationalSection A ρ := by
  let o : R → R := fun z => (QuotientAddGroup.mk z : R ⧸ A.toAddSubgroup).out
  have h : ∀ z, o z - z ∈ A := fun z => (QuotientAddGroup.eq_iff_sub_mem (N := A.toAddSubgroup)).1 (QuotientAddGroup.out_eq' _)
  refine ⟨fun z => o z - o 0, fun z => ?_, fun z z' e => ?_, sub_self _⟩
  · convert sub_mem (h z) (h 0) using 1; ring
  · simp only [o, (QuotientAddGroup.eq_iff_sub_mem (N := A.toAddSubgroup)).2 e]
section
variable (γ : PairedRepresentationBounds H R) (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ arithmetic_function_family_of_intertwining Λ ν 0)
include γ nd hs
theorem power_series_map_of_derivations (hy : ∀ i, i ∉ s → y i = 0) (h_loc_8439 : ∀ i, i ∉ s → z i = 0) (e : F H s (a + y) = F H s a * F H s z) (k : ℕ)
    (hz : ∀ i, H.wt i ∉ arithmetic_function_family_of_intertwining Λ ν k → z i = 0) : ∀ i, H.wt i ∉ arithmetic_function_family_of_intertwining Λ ν (k + 1) → y i = z i := by
  have h1 := fun i => (hs i).1
  have cont_diff_at_smul_fderiv_apply : ∀ y : complex_coordinate_condition n R, (∀ i, i ∉ s → y i = 0) → (s.map fun i => y i • ad H.L R (Pi.single i 1)).sum = ad H.L R y := fun y b => by
    rw [← List.sum_toFinset _ nd, adjoint_matrix_eq]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ c => by rw [b i (mt List.mem_toFinset.2 c), zero_smul]
  have C : ∀ k, (∀ i, H.wt i ∉ arithmetic_function_family_of_intertwining Λ ν k → y i = 0) → (∀ i, H.wt i ∉ arithmetic_function_family_of_intertwining Λ ν k → z i = 0) → ∀ i, H.wt i ∉ arithmetic_function_family_of_intertwining Λ ν (k + 1) → y i = z i :=
    fun k p q i r => by
      have d1 := (γ.exists_linearization_circuit (presentation_add_mem Λ) h1 a p).2
      obtain ⟨d2, d3⟩ := γ.exists_linearization_circuit (presentation_add_mem Λ) h1 0 q
      rw [zero_add, map_eq_zero_of_condition] at d2 d3
      rw [cont_diff_at_smul_fderiv_apply y hy, e] at d1
      rw [cont_diff_at_smul_fderiv_apply z h_loc_8439] at d3
      have analytic_complexity_bound := monomial_circuit_antitone (monomial_circuit_mul (presentation_add_mem Λ) (γ.theta_map_membership (presentation_add_mem Λ) h1 a).1.2 d2) (show k + 1 ≤ _ by omega)
      exact sub_eq_zero.1 (γ.ultrametric_theta_torsion_criterion (y := y - z) (by rw [ad_sub_1]; convert sub_mem (add_mem analytic_complexity_bound d3) d1 using 1; noncomm_ring) r)
  induction k with
  | zero => exact C 0 (fun i r => hy i (mt (hs i).1 r)) hz
  | succ k ih => exact C (k + 1) (fun i r => (ih (fun j t => hz j (not_mem_successor_transport t)) i r).trans (hz i r)) hz
theorem coordinate_eq_zero_of_weight (h : ∀ i, i ∉ s → a i = 0) (hg : F H s a ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ) (hi : H.wt i ⬝ᵥ μ ≤ 0) : a i = 0 := by
  have p := (γ.theta_map_membership (presentation_add_mem Λ) (fun i => (hs i).1) a).1
  have hS : ∀ v ∈ arithmetic_function_family_of_intertwining Λ μ 0, ∀ w ∈ arithmetic_function_family_of_intertwining Λ μ 0, v + w ∈ arithmetic_function_family_of_intertwining Λ μ 0 := fun v c w d =>
    ⟨add_mem c.1 d.1, by have := c.2; have := d.2; rw [add_dotProduct]; omega⟩
  have m : ∀ j, j ∈ s.filter (fun j => 0 < H.wt j ⬝ᵥ μ) ↔ j ∈ s ∧ 0 < H.wt j ⬝ᵥ μ := by simp
  obtain ⟨b, ⟨evr_100, blm_100⟩, -⟩ := γ.addition_formula_derivatives (ν := ν) (g := F H s a) hS (nd.filter fun j => 0 < H.wt j ⬝ᵥ μ) (fun j => by
    rw [m, hs]; exact ⟨fun c => ⟨⟨c.1.1, c.2⟩, c.1.2⟩, fun c => ⟨⟨c.1.1, c.2⟩, c.1.2⟩⟩) ⟨p.1, fun c d f =>
      (em (H.wt c - H.wt d ∈ arithmetic_function_family_of_intertwining Λ μ 0)).elim (fun r => p.2 c d fun t => f ⟨r, t.2⟩) (((mem_padic_subfield_top_iff γ).1 hg).2 c d)⟩
  rw [filter_zero_terms _ fun j _ c => evr_100 j fun d => by simp [((m j).1 d).2] at c] at blm_100
  rw [(γ.addition_formula_derivatives (presentation_add_mem Λ) nd hs p).unique ⟨h, rfl⟩ ⟨fun j c => evr_100 j fun d => c ((m j).1 d).1, blm_100⟩]
  exact evr_100 i fun d => hi.not_gt ((m i).1 d).2
variable {ρ : R → R} (σ : FilteredRationalSection A ρ)
include σ
theorem coeff_residue (hg : g ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν) : ∃ a : complex_coordinate_condition n R, (∀ i, i ∉ s → a i = 0) ∧ (∀ i, ρ (a i) = a i) ∧ ∃ v ∈ bounded_lattice_pairs_of_mem H Λ A ν, F H s a = g * v := by
  have h1 := fun i => (hs i).1
  have : ∀ k, ∃ a : complex_coordinate_condition n R, (∀ i, i ∉ s → a i = 0) ∧ (∀ i, H.wt i ∉ arithmetic_function_family_of_intertwining Λ ν k → ρ (a i) = a i) ∧ ∃ v ∈ bounded_lattice_pairs_of_mem H Λ A ν, F H s a = g * v := fun k => by
    induction k with
    | zero =>
      obtain ⟨a, ⟨a1, a2⟩, -⟩ := γ.addition_formula_derivatives (presentation_add_mem Λ) nd hs ((mem_padic_subfield_top_iff γ).1 hg)
      exact ⟨a, a1, fun i r => by rw [a1 i (mt (h1 i) r), σ.zero], 1, one_mem _, by rw [a2, mul_one]⟩
    | succ k ih =>
      obtain ⟨a, a1, a2, v, v1, v2⟩ := ih
      obtain ⟨b, ⟨evr_100, blm_100⟩, -⟩ := γ.addition_formula_derivatives (presentation_add_mem Λ) nd hs (mul_mem (γ.theta_map_membership (presentation_add_mem Λ) h1 a).1 (γ.theta_map_membership (presentation_add_mem Λ) h1 fun i => ρ (a i) - a i).1)
      have := power_series_map_of_derivations γ nd hs (a := a) (y := b - a) (z := fun i => ρ (a i) - a i) (fun i r => by simp [a1 i r, evr_100 i r])
        (fun i r => by simp [a1 i r, σ.zero]) (by rw [add_sub_cancel, blm_100]) k fun i r => sub_eq_zero.2 (a2 i r)
      refine ⟨b, evr_100, fun i r => ?_, _, mul_mem v1 (list_product_mem (s := s) (a := fun i => ρ (a i) - a i) fun i r =>
        coordinate_mem_padic_subfield (h1 i r).1 (h1 i r).2 (σ.sub _)), by rw [← blm_100, v2, mul_assoc]⟩
      rw [show b i = ρ (a i) from sub_left_inj.1 (this i r)]
      exact σ.eq _ _ (σ.sub _)
  obtain ⟨k, hk⟩ := Finite.exists_le fun i => (H.wt i ⬝ᵥ ν).toNat
  obtain ⟨a, a1, a2, r⟩ := this k
  exact ⟨a, a1, fun i => a2 i fun c => by have := c.2; have := hk i; omega, r⟩
theorem eq_of_admissible_parameter_pair (γ' : PairedRepresentationBounds H A) (a1 : ∀ i, i ∉ s → a i = 0) (evr_100 : ∀ i, i ∉ s → b i = 0) (a2 : ∀ i, ρ (a i) = a i) (blm_100 : ∀ i, ρ (b i) = b i)
    (h : admissible_parameter_pair H Λ A (F H s b) (F H s a)) : b = a := by
  have h1 := fun i => (hs i).1
  obtain ⟨v, v1, e⟩ := h
  obtain ⟨-, u, u1, mem_subfield_of_algebraic_sequence⟩ := γ.theta_map_membership (presentation_add_mem Λ) h1 a
  have p := mul_mem u1 (γ.theta_map_membership (presentation_add_mem Λ) h1 b).1
  rw [e, ← mul_assoc, mem_subfield_of_algebraic_sequence, one_mul] at p
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, rfl⟩ := exists_supported_product_coordinates γ' nd hs (mem_valued_group_of_entries γ γ' ((mem_padic_subfield_top_iff γ).2 p) (matrix_entry_mem_1 γ'.two v1))
  have : ∀ k i, H.wt i ∉ arithmetic_function_family_of_intertwining Λ ν k → z i = 0 := fun k => by
    induction k with
    | zero => exact fun i r => determinant_product_equations_of_fintype i (mt (h1 i) r)
    | succ k ih =>
      intro i r
      have q := power_series_map_of_derivations γ nd hs (a := a) (y := b - a) (fun i r => by simp [a1 i r, evr_100 i r]) determinant_product_equations_of_fintype (by rw [add_sub_cancel, e]) k ih i r
      rw [← q, Pi.sub_apply, ← a2, ← blm_100, σ.eq (b i) (a i) (by rw [← Pi.sub_apply, q]; exact map_zeta_ratio_inv_action i), sub_self]
  rw [show z = 0 from funext fun i => this (H.wt i ⬝ᵥ ν).toNat i fun c => by have := c.2; omega, map_eq_zero_of_condition, mul_one] at e
  exact (γ.addition_formula_derivatives (presentation_add_mem Λ) nd hs (γ.theta_map_membership (presentation_add_mem Λ) h1 b).1).unique ⟨evr_100, rfl⟩ ⟨a1, e⟩
end
theorem joint_filtration_of_coordinate_dependence_1 (γ : PairedRepresentationBounds H R) (ν) (hg : g ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ) : ∃ u ∈ U H ⊤ {v | v ∈ arithmetic_function_family_of_intertwining Λ μ 0 ∧ 0 < v ⬝ᵥ ν},
    ∃ u' ∈ U H ⊤ {v | v ∈ arithmetic_function_family_of_intertwining Λ μ 0 ∧ v ⬝ᵥ ν ≤ 0}, g = u * u' := by
  obtain ⟨s, nd, -, hs⟩ := smooth_exterior_expression (H := H) {v | v ∈ arithmetic_function_family_of_intertwining Λ μ 0 ∧ 0 < v ⬝ᵥ ν}
  obtain ⟨s', eq_zero_of_pairing_vanishes_1, -, hs'⟩ := smooth_exterior_expression (H := H) {v | v ∈ arithmetic_function_family_of_intertwining Λ μ 0 ∧ v ⬝ᵥ ν ≤ 0}
  obtain ⟨a, ⟨-, rfl⟩, -⟩ := γ.addition_formula_derivatives (presentation_add_mem Λ) (nd.append eq_zero_of_pairing_vanishes_1 fun i p q => ((hs i).1 p).2.not_ge ((hs' i).1 q).2) (fun i => by
    rw [List.mem_append, hs, hs']
    exact ⟨fun c => c.elim And.left And.left, fun c => (lt_or_ge 0 _).imp (And.intro c) (And.intro c)⟩) ((mem_padic_subfield_top_iff γ).1 hg)
  exact ⟨F H s a, list_product_mem fun i p => root_element_mem (ne_zero_of_mem_transport ((hs i).1 p).1) ((hs i).1 p) trivial, F H s' a,
    list_product_mem fun i p => root_element_mem (ne_zero_of_mem_transport ((hs' i).1 p).1) ((hs' i).1 p) trivial, by simp [F]⟩
theorem refine (σ : Std H) (ν : Fin l → ℤ) : ∃ μ, BoundedProductRing H Λ μ ∧ ∀ i, 0 < H.wt i ⬝ᵥ μ → 0 ≤ H.wt i ⬝ᵥ ν := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun i => |H.wt i ⬝ᵥ 1|
  have k : ∀ i, H.wt i ⬝ᵥ ν < 0 → H.wt i ⬝ᵥ ((M + 1) • ν + 1) < 0 := fun i h => by
    have := abs_le.1 (hM i)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    nlinarith
  refine ⟨(M + 1) • ν + 1, fun i p q e => ?_, fun i h => not_lt.1 fun c => (k i c).not_gt h⟩
  obtain ⟨j, f⟩ := adj_100 σ i
  have shifted_commutator_sandwich_eq_zero := k i
  have mul_106 := k j
  rw [weight_dot_eq_neg_of_add_eq_zero f, weight_dot_eq_neg_of_add_eq_zero f] at mul_106
  have z : H.wt i ⬝ᵥ ν = 0 := by omega
  rw [dotProduct_add, dotProduct_smul, z, smul_zero, zero_add] at e
  exact bounded_product_of_standard σ i p q e
variable (ν) in
def PeriodGrowthBounds : AddSubmonoid (Fin l → ℤ) := ⟨⟨{v | v ⬝ᵥ ν ≤ 0}, fun {a b} p q => by
  show (a + b) ⬝ᵥ ν ≤ 0; rw [add_dotProduct]; exact add_nonpos p q⟩, (zero_dotProduct ν).le⟩
theorem map_matrix_mem_unipotent {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R)) (h : g ∈ U H A Ψ) : φ.mapMatrix g ∈ U H ⊤ Ψ :=
  unipotent_induction (P := fun g => φ.mapMatrix g ∈ U H ⊤ Ψ) (by rw [map_one]; exact one_mem _) (fun i p q a _ => by
    rw [map_matrix_generator _ h2]; exact root_element_mem p q trivial) (fun _ _ p q => by rw [map_mul]; exact mul_mem p q) h
theorem map_mem_monomial_circuit {R' : Type} [CommRing R'] (φ : R →+* R') (h : g ∈ HomogeneousMonomialCircuit H R Ψ) : φ.mapMatrix g ∈ HomogeneousMonomialCircuit H R' Ψ := fun a b f => by
  rw [RingHom.mapMatrix_apply, map_apply, h a b f, map_zero]
section
variable [IsLocalRing R] (γ : SeparatedWeightBounds H R)
variable (H R Λ ν) in
def IntegralFieldRealization : Submonoid (transform_compatible n R) where
  carrier := {y | y ∈ G H Λ ⊤ ∧ (residue R).mapMatrix y ∈ HomogeneousMonomialCircuit H _ (PeriodGrowthBounds ν)}
  one_mem' := ⟨one_mem _, map_mem_monomial_circuit _ (diagonal_mem_circuit_of_zero_mem (zero_mem _) _)⟩
  mul_mem' := fun p q => ⟨mul_mem p.1 q.1, by rw [map_mul]; exact mul_mem_homogeneous_circuit p.2 q.2 fun _ c _ d => add_mem c d⟩
include γ
theorem SeparatedWeightBounds.mem_integral_realization_of_weights (h : g ∈ U H ⊤ Ψ) (k : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν ≤ 0) : g ∈ IntegralFieldRealization H R Λ ν :=
  ⟨period_subspace_le_growth (unipotent_membership_mono h fun i p q => (k i p q).1), map_mem_monomial_circuit _ (γ.toPairedRepresentationBounds.unipotent_le_weight_submonoid (C := PeriodGrowthBounds ν) (fun i p q => (k i p q).2) h).2⟩
theorem SeparatedWeightBounds.exists_opposite_weight_factorization (exi_138 : finite_matrix_condition_1 H R Λ) (h : g ∈ IntegralFieldRealization H R Λ ν) : ∃ v ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν, (residue R).mapMatrix v = 1 ∧
    ∃ m ∈ G H (homogeneous_pullback_vanishing Λ (-ν)) ⊤, ∃ v' ∈ bounded_lattice_pairs_of_mem H Λ ⊤ (-ν), g = v * m * v' := by
  obtain ⟨g', -, e⟩ := exists_right_inverse_mem γ.toPairedRepresentationBounds h.1
  obtain ⟨v, v1, v', v2, m, m1, rfl⟩ := exi_138 (-ν) g h.1 (is_unit_lead_of_mul_eq_one e fun a b f => (residue_eq_zero_iff _).1
    (h.2 a b fun c => by have c : (H.wt a - H.wt b) ⬝ᵥ ν ≤ 0 := c; rw [dotProduct_neg] at f; omega))
  rw [neg_neg] at v1
  refine ⟨v, v1, ?_, m, m1, v', v2, rfl⟩
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := exists_right_inverse γ.toPairedRepresentationBounds v2
  obtain ⟨m', p1, p2⟩ := exists_right_inverse_mem γ.toPairedRepresentationBounds m1
  have := mul_mem (mul_mem h (γ.mem_integral_realization_of_weights u1 fun i _ q => ⟨q.1, by have := q.2; rw [dotProduct_neg] at this; omega⟩))
    (show m' ∈ IntegralFieldRealization H R Λ ν from ⟨filtration_antitone inf_le_left p1, map_mem_monomial_circuit _ (directional_difference_le_succ (mem_homogeneous_monomial_circuit_1 p1) fun v c =>
      (neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (mem_orthogonal_top_iff.1 c).2)).le)⟩)
  rw [mul_assoc _ v', mem_subfield_of_algebraic_sequence, mul_one, mul_assoc, p2, mul_one] at this
  have o : (1 : transform_compatible n (ResidueField R)) ∈ HomogeneousMonomialCircuit H _ (PeriodGrowthBounds ν) := diagonal_mem_circuit_of_zero_mem (zero_mem (PeriodGrowthBounds ν)) _
  exact sub_eq_zero.1 (eq_zero_of_disjoint_supports ((mem_padic_subfield_top_iff (Λ := Λ) (ν := ν) (γ.map (residue R)).toPairedRepresentationBounds).1 (map_matrix_mem_unipotent _ γ.two v1)).2 (sub_mem this.2 o)
    fun v c d => c.2.not_ge d)
theorem SeparatedWeightBounds.one_le_valuation_of_integral_ratios {ι : Type} {r : ι → transform_compatible n R} (r1 : ∀ f, r f ∈ iterated_twisted_derivation H Λ ⊤) (r2 : ∀ g ∈ iterated_twisted_derivation H Λ ⊤, ∃ f, ∃ t ∈ T H ⊤, g = r f * t) (ν)
    (hg : g ∈ G H Λ ⊤) : ∃ μ, ∃ u ∈ U H ⊤ {v | v ∈ arithmetic_function_family_of_intertwining Λ μ 0 ∧ 0 < v ⬝ᵥ ν}, ∃ y ∈ IntegralFieldRealization H R Λ ν,
      g = u * y ∨ ∃ f i, H.wt i ∈ arithmetic_function_family_of_intertwining Λ ν 0 ∧ H.wt i ⬝ᵥ μ ≤ 0 ∧ g = r f * (u * y) := by
  have σ := γ.exists_uniformization_lattice
  obtain ⟨μ, m1, dot_product_singleton_words⟩ := refine (Λ := Λ) σ ν
  have lo : ∀ {μ} {u : transform_compatible n R}, u ∈ U H ⊤ {v | v ∈ arithmetic_function_family_of_intertwining Λ μ 0 ∧ v ⬝ᵥ ν ≤ 0} → u ∈ IntegralFieldRealization H R Λ ν := fun h => γ.mem_integral_realization_of_weights h fun _ _ q => ⟨q.1.1, q.2⟩
  obtain ⟨u, a1, s, a2, y, a3, rfl⟩ := γ.left_mul_mem_of_stable_generators m1 m1.exi_106 (J := {y | y ∈ IntegralFieldRealization H R Λ ν}) (one_mem (IntegralFieldRealization H R Λ ν)) (fun i a p q c y hy =>
    mul_mem (show x H i a ∈ IntegralFieldRealization H R Λ ν from c.elim (fun c => γ.mem_integral_realization_of_weights (root_element_mem (Ψ := {H.wt i}) p rfl trivial) fun j _ e => by
        obtain ⟨k, f⟩ := adj_100 σ i
        have := dot_product_singleton_words k
        rw [weight_dot_eq_neg_of_add_eq_zero f, weight_dot_eq_neg_of_add_eq_zero f, ← dotProduct_neg] at this
        rw [show H.wt j = H.wt i from e]
        exact ⟨q, by omega⟩)
      fun c => ⟨root_element_mem_1 p q trivial, by
        rw [map_matrix_generator _ γ.two, (residue_eq_zero_iff _).2 c, root_element_zero]; exact diagonal_mem_circuit_of_zero_mem (zero_mem _) _⟩) hy) hg
  obtain ⟨f, t, t1, rfl⟩ := r2 s a2
  have le_one_sub_inv_mul : t * y ∈ IntegralFieldRealization H R Λ ν := mul_mem ⟨mem_group_of_mem_torus t1, map_mem_monomial_circuit _ (torus_le_weight_submonoid (PeriodGrowthBounds ν) t1).2⟩ a3
  obtain ⟨c1, w, c2, ω, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := r1 f
  obtain ⟨μ', d1⟩ := exists_dual_coordinate_expansion w.symm μ
  by_cases h : ∃ i, H.wt i ∈ arithmetic_function_family_of_intertwining Λ ν 0 ∧ H.wt i ⬝ᵥ μ' ≤ 0
  · obtain ⟨i, h1, h2⟩ := h
    obtain ⟨u1, evr_100, blm_100⟩ : ∃ y ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ', u * r f = r f * y :=
      unipotent_induction (P := fun u => ∃ y ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ', u * r f = r f * y) ⟨1, one_mem _, by simp⟩ (fun i p q a _ =>
        let ⟨_, _, e1, _, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := c2.pass γ.toPairedRepresentationBounds c1 p q.1
        ⟨_, coordinate_mem_padic_subfield (A := ⊤) spe_100 (by rw [e1, d1]; exact q.2) trivial, finite_prime_condition_of_max_valuation_diff a⟩) (fun a b ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ =>
          ⟨y * z, mul_mem mixed_anticommutator_eq_scaled_delta map_zeta_ratio_inv_action, by rw [mul_assoc, determinant_product_equations_of_fintype, ← mul_assoc, y2, mul_assoc]⟩) a1
    obtain ⟨v, v1, v', v2, rfl⟩ := joint_filtration_of_coordinate_dependence_1 γ.toPairedRepresentationBounds ν evr_100
    exact ⟨μ', v, v1, _, mul_mem (lo v2) le_one_sub_inv_mul, Or.inr ⟨f, i, h1, h2, by rw [← mul_assoc u, blm_100]; simp only [mul_assoc]⟩⟩
  obtain ⟨ν', d2⟩ := exists_dual_coordinate_expansion w.symm ν
  have d3 : ∀ v, w v ⬝ᵥ ν = v ⬝ᵥ ν' := fun v => by rw [← d2, w.symm_apply_apply]
  have shifted_commutator_sandwich_eq_zero : ∀ i, H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ν → 0 ≤ H.wt i ⬝ᵥ ν' := fun i p q => by
    obtain ⟨j, e, -⟩ := c2.ex γ.toPairedRepresentationBounds c1 i
    rw [← d3, ← e]
    exact dot_product_singleton_words j (by rw [e, ← d1, w.symm_apply_apply]; exact not_le.1 fun c => h ⟨i, ⟨p, q⟩, c⟩)
  obtain ⟨τ, e1, e2⟩ := refine (Λ := Λ) σ (ν + ν')
  have mul_106 : ∀ v, AlgebraicCoordinateData H τ Λ v → 0 ≤ v ⬝ᵥ ν' ∧ 0 ≤ v ⬝ᵥ ν := by
    rintro _ ⟨⟨i, rfl⟩, p, q⟩
    obtain ⟨j, e⟩ := adj_100 σ i
    have bracket_quadratic_form_le := e2 i q
    have definable_formula_exists_arrays := shifted_commutator_sandwich_eq_zero i p
    have eva_104 := shifted_commutator_sandwich_eq_zero j (adjoint_mem_marked_fiber e p)
    rw [weight_dot_eq_neg_of_add_eq_zero e, weight_dot_eq_neg_of_add_eq_zero e] at eva_104
    rw [dotProduct_add] at bracket_quadratic_form_le
    omega
  obtain rfl := σ.invariant_pairing_unique e1 (fun v p => (mul_106 v p).1) (fun v p => (mul_106 v p).2) curve_point_vanishing_of_fiber_hypotheses fun v => integer_ring_criterion_of_saturation v ▸ d3 v
  obtain ⟨v, v1, v', v2, rfl⟩ := joint_filtration_of_coordinate_dependence_1 γ.toPairedRepresentationBounds ν a1
  exact ⟨μ, v, v1, _, mul_mem (lo v2) (mul_mem ⟨c1, map_mem_monomial_circuit _ fun a b c => c2 a b fun e => c (show (H.wt a - H.wt b) ⬝ᵥ ν ≤ 0 by
    rw [sub_dotProduct, e, d3, sub_self])⟩ le_one_sub_inv_mul), Or.inl (by simp only [mul_assoc])⟩
end

end finite_scale_index.growth_subalgebra.binary_lie_comparison_property
