import P.ArithmeticFunctionFamilyOfIntertwining_M87364
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
variable {S : Set (Fin l → ℤ)} {ν : Fin l → ℤ} {j k : ℕ} {M M' g : transform_compatible n R}

variable (H) in
def F (s : List (Fin n)) (a : complex_coordinate_condition n R) : transform_compatible n R := (s.map fun i => x H i (a i)).prod
theorem monomial_circuit_antitone (h : M ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining S ν k)) (e : j ≤ k) : M ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining S ν j) :=
  directional_difference_le_succ h fun _ a => ⟨a.1, (Int.ofNat_le.2 e).trans_lt a.2⟩
theorem ne_zero_of_mem_transport {v} (h : v ∈ arithmetic_function_family_of_intertwining S ν k) : v ≠ 0 := fun e => by have := h.2; rw [e, zero_dotProduct] at this; omega
theorem monomial_filtration_separated (h : ∀ k, M ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining S ν k)) : M = 0 := Matrix.ext fun i j =>
  h ((H.wt i - H.wt j) ⬝ᵥ ν).toNat i j fun a => a.2.not_ge (Int.self_le_toNat _)
theorem assemble_one_eq_one : SurjectiveParabolicLieEndomorphism H.L (1 : transform_compatible n R) := fun y => by simp
section
variable (hS : ∀ v ∈ S, ∀ w ∈ S, v + w ∈ S)
include hS
theorem monomial_circuit_mul (h : M ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining S ν j)) (h' : M' ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining S ν k)) : M * M' ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining S ν (j + k + 1)) :=
  mul_mem_homogeneous_circuit h h' fun v a w b => ⟨hS v a.1 w b.1, by have := a.2; have := b.2; rw [add_dotProduct]; push_cast; omega⟩
variable (H R ν) in
def EquivariantThetaMap : Submonoid (transform_compatible n R) where
  carrier := {g | SurjectiveParabolicLieEndomorphism H.L g ∧ g - 1 ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining S ν 0)}
  one_mem' := ⟨assemble_one_eq_one, by simp⟩
  mul_mem' := fun {a b} x y => ⟨x.1.mul y.1, by
    rw [show a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) by noncomm_ring]
    exact add_mem (add_mem (monomial_circuit_antitone (monomial_circuit_mul hS x.2 y.2) (by omega)) x.2) y.2⟩
theorem PairedRepresentationBounds.root_element_mem_of_weight (γ : PairedRepresentationBounds H R) {i} (h : H.wt i ∈ arithmetic_function_family_of_intertwining S ν 0) (a : R) : x H i a ∈ EquivariantThetaMap H R ν hS := ⟨γ.root_element_lie_automorphism (ne_zero_of_mem_transport h) a, by
  rw [x, add_assoc, add_sub_cancel_left, pow_two (ad H.L R (Pi.single i 1))]
  exact add_mem (Submodule.smul_mem _ _ (ad_single_mem_homogeneous_circuit h)) (Submodule.smul_mem _ _ (monomial_circuit_antitone (monomial_circuit_mul hS (ad_single_mem_homogeneous_circuit h) (ad_single_mem_homogeneous_circuit h)) (by omega)))⟩
variable (γ : PairedRepresentationBounds H R) {s : List (Fin n)}
include γ
theorem PairedRepresentationBounds.theta_map_membership (h : ∀ i ∈ s, H.wt i ∈ arithmetic_function_family_of_intertwining S ν 0) (a : complex_coordinate_condition n R) :
    F H s a ∈ EquivariantThetaMap H R ν hS ∧ ∃ g ∈ EquivariantThetaMap H R ν hS, g * F H s a = 1 := by
  induction s with
  | nil => exact ⟨one_mem _, 1, one_mem _, one_mul _⟩
  | cons i s ih =>
    obtain ⟨h1, g, h2, h3⟩ := ih fun j b => h j (List.mem_cons_of_mem _ b)
    have hi := h i List.mem_cons_self
    refine ⟨mul_mem (γ.root_element_mem_of_weight hS hi _) h1, _, mul_mem h2 (γ.root_element_mem_of_weight hS hi (-a i)), ?_⟩
    show _ * (x H i (a i) * F H s a) = 1
    rw [mul_assoc, ← mul_assoc (x H i _), γ.root_subgroup_add (ne_zero_of_mem_transport hi), neg_add_cancel, root_element_zero, one_mul, h3]
theorem PairedRepresentationBounds.exists_linearization_circuit (h : ∀ i ∈ s, H.wt i ∈ arithmetic_function_family_of_intertwining S ν 0) (a : complex_coordinate_condition n R) {y : complex_coordinate_condition n R} (hy : ∀ i, H.wt i ∉ arithmetic_function_family_of_intertwining S ν k → y i = 0) :
    F H s (a + y) - F H s a ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining S ν k) ∧
      F H s (a + y) - F H s a - (s.map fun i => y i • ad H.L R (Pi.single i 1)).sum ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining S ν (k + 1)) := by
  induction s with
  | nil => simp [F]
  | cons i s ih =>
    have hs := fun j b => h j (List.mem_cons_of_mem _ b)
    obtain ⟨h1, h2⟩ := ih hs
    have hi := h i List.mem_cons_self
    obtain ⟨h3, h4⟩ : y i • ad H.L R (Pi.single i 1) ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining S ν k) ∧
        x H i (a i + y i) - x H i (a i) - y i • ad H.L R (Pi.single i 1) ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining S ν (k + 1)) := by
      by_cases b : H.wt i ∈ arithmetic_function_family_of_intertwining S ν k
      · refine ⟨Submodule.smul_mem _ _ (ad_single_mem_homogeneous_circuit b), ?_⟩
        rw [show x H i (a i + y i) - x H i (a i) - y i • ad H.L R (Pi.single i 1) =
          (Ring.inverse 2 * ((a i + y i) ^ 2 - a i ^ 2)) • (ad H.L R (Pi.single i 1) * ad H.L R (Pi.single i 1)) by
            rw [x, x, pow_two (ad H.L R (Pi.single i 1))]; generalize ad H.L R (Pi.single i 1) * ad H.L R (Pi.single i 1) = Q; generalize ad H.L R (Pi.single i 1) = P; module]
        exact Submodule.smul_mem _ _ (monomial_circuit_antitone (monomial_circuit_mul hS (ad_single_mem_homogeneous_circuit b) (ad_single_mem_homogeneous_circuit hi)) (by omega))
      · simp [hy i b]
    have h5 := add_mem (monomial_circuit_antitone h4 k.le_succ) h3
    rw [sub_add_cancel] at h5
    have abv_100 := add_mem (monomial_circuit_mul hS h5 (γ.theta_map_membership hS hs (a + y)).1.2) (monomial_circuit_antitone (monomial_circuit_mul hS (γ.root_element_mem_of_weight hS hi (a i)).2 h1) (show k + 0 + 1 ≤ _ by omega))
    simp only [F, List.map_cons, List.prod_cons, List.sum_cons, Pi.add_apply] at *
    exact ⟨by convert add_mem (add_mem (monomial_circuit_antitone abv_100 (by omega)) h5) h1 using 1; noncomm_ring,
      by convert add_mem (add_mem (monomial_circuit_antitone abv_100 (by omega)) h4) h2 using 1; noncomm_ring⟩
theorem PairedRepresentationBounds.addition_formula_derivatives (nd : s.Nodup) (h : ∀ i, i ∈ s ↔ H.wt i ∈ arithmetic_function_family_of_intertwining S ν 0) (hg : g ∈ EquivariantThetaMap H R ν hS) :
    ∃! a : complex_coordinate_condition n R, (∀ i, i ∉ s → a i = 0) ∧ g = F H s a := by
  have h1 := fun i => (h i).1
  have cont_diff_at_smul_fderiv_apply : ∀ y : complex_coordinate_condition n R, (∀ i, i ∉ s → y i = 0) → (s.map fun i => y i • ad H.L R (Pi.single i 1)).sum = ad H.L R y := fun y b => by
    rw [← List.sum_toFinset _ nd, adjoint_matrix_eq]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ c => by rw [b i (mt List.mem_toFinset.2 c), zero_smul]
  refine existsUnique_of_exists_of_unique ?_ fun a b ⟨a1, a2⟩ ⟨evr_100, blm_100⟩ => ?_
  · have : ∀ k, ∃ a : complex_coordinate_condition n R, (∀ i, i ∉ s → a i = 0) ∧ g - F H s a ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining S ν k) := fun k => by
      induction k with
      | zero => exact ⟨0, fun _ _ => rfl, sub_sub_sub_cancel_right g _ 1 ▸ sub_mem hg.2 (γ.theta_map_membership hS h1 0).1.2⟩
      | succ k ih =>
        obtain ⟨a, a1, a2⟩ := ih
        obtain ⟨-, u, u1, mem_subfield_of_algebraic_sequence⟩ := γ.theta_map_membership hS h1 a
        have triple_sub_one_mul_eq_zero := monomial_circuit_antitone (monomial_circuit_mul hS u1.2 a2) (show k + 1 ≤ _ by omega)
        obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := adjoint_raises_monomial_degree γ (by
          rw [sub_mul, one_mul, sub_add_cancel, mul_sub, mem_subfield_of_algebraic_sequence, add_sub_cancel]; exact u1.1.mul hg.1)
          (add_mem (monomial_circuit_antitone triple_sub_one_mul_eq_zero k.le_succ) a2)
        have h_le_4472 : ∀ i, i ∉ s → y i = 0 := fun i b => γ.ultrametric_theta_torsion_criterion (monomial_circuit_antitone mixed_anticommutator_eq_scaled_delta k.zero_le) (mt (h i).2 b)
        refine ⟨a + y, fun i b => by simp [a1 i b, h_le_4472 i b], ?_⟩
        convert sub_mem (sub_mem y2 triple_sub_one_mul_eq_zero) (γ.exists_linearization_circuit hS h1 a fun i => γ.ultrametric_theta_torsion_criterion mixed_anticommutator_eq_scaled_delta).2 using 1
        rw [cont_diff_at_smul_fderiv_apply y h_le_4472]; abel
    obtain ⟨a, a1, a2⟩ := this (Finset.univ.sup fun p : Fin n × Fin n => ((H.wt p.1 - H.wt p.2) ⬝ᵥ ν).toNat)
    exact ⟨a, a1, sub_eq_zero.1 (Matrix.ext fun i j => a2 i j fun c => c.2.not_ge ((Int.self_le_toNat _).trans
      (Int.ofNat_le.2 (Finset.le_sup (f := fun p : Fin n × Fin n => ((H.wt p.1 - H.wt p.2) ⬝ᵥ ν).toNat) (Finset.mem_univ (i, j))))))⟩
  · obtain ⟨y, rfl⟩ : ∃ y, b = a + y := ⟨b - a, by simp⟩
    have h_le_4472 : ∀ i, i ∉ s → y i = 0 := fun i c => by simpa [a1 i c] using evr_100 i c
    rw [γ.inj (y := y) (monomial_filtration_separated (H := H) (S := S) (ν := ν) ?_), add_zero]
    intro k
    induction k with
    | zero => exact ad_mem_of_support_subset fun i c => h_le_4472 i (mt (h i).1 c)
    | succ k ih =>
      have := (γ.exists_linearization_circuit hS h1 a fun i => γ.ultrametric_theta_torsion_criterion ih).2
      rwa [← a2, ← blm_100, sub_self, zero_sub, cont_diff_at_smul_fderiv_apply y h_le_4472, neg_mem_iff] at this
theorem PairedRepresentationBounds.universal_polynomial_eq_sum : EquivariantThetaMap H R ν hS = U H ⊤ (arithmetic_function_family_of_intertwining S ν 0) := by
  classical
  refine le_antisymm (fun g hg => ?_) (Submonoid.closure_le.2 (by rintro _ ⟨i, -, b, a, -, rfl⟩; exact γ.root_element_mem_of_weight hS b a))
  obtain ⟨a, ⟨-, rfl⟩, -⟩ := γ.addition_formula_derivatives hS (Finset.univ.filter fun i => H.wt i ∈ arithmetic_function_family_of_intertwining S ν 0).nodup_toList (by simp) hg
  refine list_prod_mem fun _ b => ?_
  obtain ⟨i, c, rfl⟩ := List.mem_map.1 b
  have d := (Finset.mem_filter.1 (Finset.mem_toList.1 c)).2
  exact Submonoid.subset_closure ⟨i, ne_zero_of_mem_transport d, d, _, trivial, rfl⟩
end

theorem abs_val_eq_one_of_valuation_eq_one {c : ℕ} (h : IsUnit (c.factorial : R)) {m : ℤ} (m0 : m ≠ 0) (hm : m.natAbs ≤ c) : IsUnit (m : R) :=
  isUnit_of_dvd_unit (by exact_mod_cast Int.cast_dvd_cast (α := R) _ _ (Int.natAbs_dvd.1
    (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 m0) hm)))) h
theorem determinant_eq_int_cast : (scaled_mul_mem_filtration H.L R).det = ((scaled_mul_mem_filtration H.L ℤ).det : R) := by
  rw [Int.cast_det]; rfl
theorem Std.g_of_lefschetz_and_symmetric_operators (σ : Std H) {c : ℕ} (hc : (finite_scale_index.scaled_mul_mem_filtration H.L ℤ).det.natAbs + 3 ≤ c) (h : IsUnit (c.factorial : R)) : PairedRepresentationBounds H R :=
  ⟨by exact_mod_cast abs_val_eq_one_of_valuation_eq_one h (m := 2) (by norm_num) (by omega), by exact_mod_cast abs_val_eq_one_of_valuation_eq_one h (m := 3) (by norm_num) (by omega),
    determinant_eq_int_cast (H := H) (R := R) ▸ abs_val_eq_one_of_valuation_eq_one h (fun e => σ.scaled_mul_mem_filtration (by rw [determinant_eq_int_cast, e, Int.cast_zero])) (by omega), fun i hi => by
      have := congrArg (Int.castRingHom R).mapMatrix (σ.mem_of_coordinate_extension i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from coeff_derivative_recurrence i] at this
      rw [coeff_derivative_recurrence]; exact this⟩
theorem AffineRelationSystem.exists_adjoin_coeffs_of_valuation_cover {c : ℕ} {A : Subring R} (h : AffineRelationSystem c A) : IsUnit (c.factorial : A) :=
  let ⟨b, h1, h2⟩ := h; IsUnit.of_mul_eq_one_right ⟨b, h1⟩ (Subtype.ext (by simpa using h2))
theorem AffineRelationSystem.unit' {c : ℕ} {A : Subring R} (h : AffineRelationSystem c A) : IsUnit (c.factorial : R) :=
  let ⟨b, _, h2⟩ := h; IsUnit.of_mul_eq_one_right b h2

section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem map_matrix_generator (h : IsUnit (2 : R)) (i) (a : R) : φ.mapMatrix (x H i a) = x H i (φ a) := by
  have e : φ.mapMatrix (ad H.L R (Pi.single i 1)) = ad H.L R' (Pi.single i 1) := by rw [coeff_derivative_recurrence, coeff_derivative_recurrence]; ext; simp
  have s : ∀ (b : R) (M : transform_compatible n R), φ.mapMatrix (b • M) = φ b • φ.mapMatrix M := fun b M => by ext; simp
  rw [x, x, map_add, map_add, map_one, s, s, map_pow, e, map_mul, map_pow, show φ (Ring.inverse 2) = Ring.inverse 2 from
    (Ring.eq_mul_inverse_iff_mul_eq _ 1 _ (map_ofNat φ 2 ▸ h.map φ)).2 (by
      rw [← map_ofNat φ 2, ← map_mul, Ring.inverse_mul_cancel _ h, map_one]) |>.trans (one_mul _)]
theorem map_end_pow_apply (ν) (u : Rˣ) : φ.mapMatrix (H.exists_uniform_valuation_bound_of_is_algebraic ν u) = H.exists_uniform_valuation_bound_of_is_algebraic ν (Units.map φ u) := by
  rw [RingHom.mapMatrix_apply, WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, diagonal_map (map_zero φ), WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic]
  simp only [← map_zpow]; rfl
end
theorem map_unipotent_subtype (A : Subring R) (h : IsUnit (2 : A)) (Ψ) : (U H (⊤ : Subring A) Ψ).map A.subtype.mapMatrix = U H A Ψ := by
  refine (MonoidHom.map_mclosure _ _).trans (congrArg _ (Set.ext fun g => ⟨?_, ?_⟩))
  · rintro ⟨_, ⟨i, a1, a2, a, -, rfl⟩, rfl⟩; exact ⟨i, a1, a2, a, a.2, map_matrix_generator _ h i a⟩
  · rintro ⟨i, a1, a2, a, a3, rfl⟩; exact ⟨_, ⟨i, a1, a2, ⟨a, a3⟩, trivial, rfl⟩, map_matrix_generator _ h i _⟩
theorem map_top_torus_subtype (A : Subring R) : (T H (⊤ : Subring A)).map A.subtype.mapMatrix = T H A := by
  refine (MonoidHom.map_mclosure _ _).trans (congrArg _ (Set.ext fun g => ⟨?_, ?_⟩))
  · rintro ⟨_, ⟨ν, u, -, -, rfl⟩, rfl⟩; exact ⟨ν, _, u.1.2, u⁻¹.1.2, map_end_pow_apply _ ν u⟩
  · rintro ⟨ν, u, a1, a2, rfl⟩
    exact ⟨_, ⟨ν, ⟨⟨_, a1⟩, ⟨_, a2⟩, Subtype.ext u.3, Subtype.ext u.4⟩, trivial, trivial, rfl⟩, map_end_pow_apply _ ν _⟩
theorem exists_unit_lifting_transform (A : Subring R) (h : IsUnit (2 : A)) (Λ) : (G H Λ (⊤ : Subring A)).map A.subtype.mapMatrix = G H Λ A := by
  rw [G, Submonoid.map_sup, map_top_torus_subtype, map_unipotent_subtype A h, G]

theorem parabolic_automorphism_condition_holds : parabolic_automorphism_condition_1 := fun n l H σ => ⟨_, Nat.succ_pos _, fun Λ R _ A ok ν s nd hs g hg => by
  have γ := σ.g_of_lefschetz_and_symmetric_operators le_rfl ok.exists_adjoin_coeffs_of_valuation_cover
  have γ' := σ.g_of_lefschetz_and_symmetric_operators le_rfl ok.unit'
  have hS : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
  obtain ⟨g, h0, rfl⟩ := (map_unipotent_subtype A γ.two _).ge hg
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.addition_formula_derivatives hS nd hs ((γ.universal_polynomial_eq_sum hS).ge h0)
  have e : A.subtype.mapMatrix (F H s a) = F H s fun i => (a i : R) := by
    rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => map_matrix_generator _ γ.two i _)
  have a2 : ∀ i, i ∉ s → (a i : R) = 0 := fun i b => congrArg Subtype.val (a1 i b)
  exact ⟨_, ⟨fun i => (a i).2, a2, e⟩, fun b hb => (γ'.addition_formula_derivatives hS nd hs (γ'.theta_map_membership hS (fun i => (hs i).1) _).1).unique
    ⟨hb.2.1, e.symm.trans hb.2.2⟩ ⟨a2, rfl⟩⟩⟩

end finite_scale_index.growth_subalgebra
