import P.DifferentialHeightData_M86513
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : IntegralLieBracketBasis l} {A : Subring R} {Ψ h_loc_7724 S : Set (Fin l → ℤ)} {g t : transform_compatible n R}

variable (H R) in
structure SeparatedWeightHypotheses : Prop extends PairedRepresentationBounds H R where
  exists_uniformization_lattice : Std H
  homogeneous_triple_comparison : ∀ {i j m ν}, InvariantPolynomialCorrespondence H i j m ν → IsUnit (m : R)
  sep : ∃ μ, ∀ a b, H.wt a ≠ H.wt b → IsUnit ((H.wt a ⬝ᵥ μ - H.wt b ⬝ᵥ μ : ℤ) : R)
theorem gen {ι : Type} [Fintype ι] (v : ι → Fin l → ℤ) (h : ∀ i, v i ≠ 0) : ∃ μ, ∀ i, v i ⬝ᵥ μ ≠ 0 := by
  by_contra! e
  have ev : ∀ i μ, MvPolynomial.eval μ (∑ k, MvPolynomial.C (v i k) * MvPolynomial.X k) = v i ⬝ᵥ μ := by simp [dotProduct]
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 (MvPolynomial.funext
    (p := ∏ i, ∑ k, MvPolynomial.C (v i k) * MvPolynomial.X k) (q := 0) fun μ => by
      obtain ⟨i, hi⟩ := e μ
      rw [map_prod, map_zero]; exact Finset.prod_eq_zero (Finset.mem_univ i) ((ev i μ).trans hi))
  exact h i (dotProduct_self_eq_zero.1 (by rw [← ev, hi, map_zero]))
theorem InvariantPolynomialCorrespondence.multiplicity_eq_commutator_entry (c : InvariantPolynomialCorrespondence H i j m ν) : m = (H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i := by
  have := congrFun₂ c.exists_integral_commutator_expansion i i
  simp only [Matrix.smul_apply, diagonal_apply_eq, c.two, smul_eq_mul] at this
  omega
theorem Std.exists_uniform_factorial_threshold (σ : Std H) : ∃ c, 0 < c ∧ (∀ {i j m ν}, InvariantPolynomialCorrespondence H i j m ν → m.natAbs ≤ c) ∧
    ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → SeparatedWeightHypotheses H R := by
  obtain ⟨μ, hμ⟩ := gen (fun p : {p : Fin n × Fin n // H.wt p.1 ≠ H.wt p.2} => H.wt p.1.1 - H.wt p.1.2) fun p => sub_ne_zero.2 p.2
  obtain ⟨c, hc⟩ := Finite.exists_le fun p : Fin n × Fin n =>
    ((H.L.c p.1 * H.L.c p.2 - H.L.c p.2 * H.L.c p.1) p.1 p.1).natAbs + (H.wt p.1 ⬝ᵥ μ - H.wt p.2 ⬝ᵥ μ).natAbs
  have h1 : ∀ {i j m ν}, InvariantPolynomialCorrespondence H i j m ν → m.natAbs ≤ c := fun {i j _ _} d => by
    rw [d.multiplicity_eq_commutator_entry]; exact le_of_add_le_left (hc (i, j))
  exact ⟨(finite_scale_index.scaled_mul_mem_filtration H.L ℤ).det.natAbs + 3 + c, by omega, fun d => (h1 d).trans le_add_self, fun c' e R _ u =>
    ⟨σ.g_of_lefschetz_and_symmetric_operators (le_of_add_le_left e) u, σ, fun d => abs_val_eq_one_of_valuation_eq_one u d.ne ((h1 d).trans (le_of_add_le_right e)), μ, fun a b f =>
      abs_val_eq_one_of_valuation_eq_one u (by rw [← sub_dotProduct]; exact hμ ⟨(a, b), f⟩) ((le_of_add_le_right (hc (a, b))).trans (le_of_add_le_right e))⟩⟩
theorem SeparatedWeightHypotheses.map (γ : SeparatedWeightHypotheses H R) {R' : Type} [CommRing R'] (φ : R →+* R') : SeparatedWeightHypotheses H R' :=
  ⟨⟨map_ofNat φ 2 ▸ γ.two.map φ, map_ofNat φ 3 ▸ γ.three.map φ, by
    rw [determinant_eq_int_cast, ← map_intCast φ, ← determinant_eq_int_cast]; exact γ.scaled_mul_mem_filtration.map φ, fun i hi => by
      have := congrArg (Int.castRingHom R').mapMatrix (γ.exists_uniformization_lattice.mem_of_coordinate_extension i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from coeff_derivative_recurrence i] at this
      rw [coeff_derivative_recurrence]; exact this⟩, γ.exists_uniformization_lattice, fun d => map_intCast φ _ ▸ (γ.homogeneous_triple_comparison d).map φ,
    γ.sep.imp fun _ h a b e => map_intCast φ _ ▸ (h a b e).map φ⟩
theorem Std.lie_compatible_of_orthogonal_splitting (σ : Std H) (hi : H.wt i ≠ 0) : ∃ j m ν, InvariantPolynomialCorrespondence H i j m ν := ⟨_, σ.homogeneous_triple_comparison hi (σ.adj_100 i).choose_spec.1⟩

theorem root_element_mem (hi : H.wt i ≠ 0) (h : H.wt i ∈ Ψ) {a : R} (ha : a ∈ A) : x H i a ∈ U H A Ψ :=
  Submonoid.subset_closure ⟨i, hi, h, a, ha, rfl⟩
theorem unit_image_mem (ν) {u : Rˣ} (h : u.1 ∈ A) (h' : u⁻¹.1 ∈ A) : H.exists_uniform_valuation_bound_of_is_algebraic ν u ∈ T H A := Submonoid.subset_closure ⟨ν, u, h, h', rfl⟩
theorem root_submonoid_le {M : Submonoid (transform_compatible n R)} (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, x H i a ∈ M) : U H A Ψ ≤ M :=
  Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact h i a b c d)
theorem cubic_splitting_bound {M : Submonoid (transform_compatible n R)} (h : ∀ ν (u : Rˣ), u.1 ∈ A → u⁻¹.1 ∈ A → H.exists_uniform_valuation_bound_of_is_algebraic ν u ∈ M) : T H A ≤ M :=
  Submonoid.closure_le.2 (by rintro _ ⟨ν, u, a, b, rfl⟩; exact h ν u a b)
theorem unipotent_membership_mono (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ h_loc_7724) : U H A Ψ ≤ U H A h_loc_7724 := root_submonoid_le fun i a b _ c => root_element_mem a (h i a b) c
theorem mem_group_of_mem_torus : T H A ≤ G H Λ A := le_sup_left
theorem period_subspace_le_growth : U H A Λ ≤ G H Λ A := le_sup_right
theorem mem_group_of_mem_valued_subfield : bounded_lattice_pairs_of_mem H Λ A ν ≤ G H Λ A := (unipotent_membership_mono fun _ _ a => a.1).trans period_subspace_le_growth
theorem root_element_mem_1 (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) {a : R} (ha : a ∈ A) : x H i a ∈ G H Λ A := period_subspace_le_growth (root_element_mem hi h ha)
theorem filtration_antitone {Λ' : IntegralLieBracketBasis l} (h : Λ ≤ Λ') : G H Λ A ≤ G H Λ' A := sup_le_sup_left (unipotent_membership_mono fun _ _ a => h a) _
theorem group_generator_induction {p : transform_compatible n R → Prop} (h1 : p 1) (ht : ∀ t ∈ T H A, ∀ g ∈ G H Λ A, p g → p (t * g))
    (hx : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∀ a ∈ A, ∀ g ∈ G H Λ A, p g → p (x H i a * g)) (hg : g ∈ G H Λ A) : p g := by
  have e : G H Λ A = Submonoid.closure (_ ∪ _) := (Submonoid.closure_union _ _).symm
  rw [e] at hg
  induction hg using Submonoid.closure_induction_left with
  | one => exact h1
  | mul_left y hy g hg ih =>
    rcases hy with hy | ⟨i, a, b, c, d, rfl⟩
    exacts [ht y (Submonoid.subset_closure hy) g (e.ge hg) ih, hx i a b c d g (e.ge hg) ih]
def compatible_presentation_maps {X : Type} [Monoid X] (M : Submonoid X) : Submonoid X where
  carrier := {g | ∃ g' ∈ M, g * g' = 1 ∧ g' * g = 1}
  one_mem' := ⟨1, one_mem _, one_mul _, one_mul _⟩
  mul_mem' := fun {a b} ⟨a', a1, a2, a3⟩ ⟨b', evr_100, blm_100, def_100⟩ => ⟨b' * a', mul_mem evr_100 a1,
    by rw [mul_assoc, ← mul_assoc b, blm_100, one_mul, a2], by rw [mul_assoc, ← mul_assoc a', a3, one_mul, def_100]⟩
theorem exists_right_inverse_mem_1 : T H A ≤ compatible_presentation_maps (T H A) := cubic_splitting_bound fun ν u a b => ⟨_, unit_image_mem ν (u := u⁻¹) b a, by simp [mul_le_pow_add, endomorphism_product_single]⟩
theorem PairedRepresentationBounds.exists_right_inverse (γ : PairedRepresentationBounds H R) : U H A Ψ ≤ compatible_presentation_maps (U H A Ψ) := root_submonoid_le fun i a b c d =>
  ⟨_, root_element_mem a b (neg_mem d), by simp [γ.root_subgroup_add a, root_element_zero]⟩
theorem PairedRepresentationBounds.exists_right_inverse_mem (γ : PairedRepresentationBounds H R) : G H Λ A ≤ compatible_presentation_maps (G H Λ A) :=
  sup_le (fun _ h => (exists_right_inverse_mem_1 h).imp fun _ a => ⟨mem_group_of_mem_torus a.1, a.2⟩) fun _ h => (γ.exists_right_inverse h).imp fun _ a => ⟨period_subspace_le_growth a.1, a.2⟩
theorem diagonal_mem_of_zero_mem (h : 0 ∈ S) (d : Fin n → R) : diagonal d ∈ HomogeneousMonomialCircuit H R S := fun _ _ a => diagonal_apply_ne _ fun e => a (by simpa [e])
theorem root_element_sub_one_mem (h : H.wt i ∈ S) (h' : H.wt i + H.wt i ∈ S) (a : R) : x H i a - 1 ∈ HomogeneousMonomialCircuit H R S := by
  rw [x, add_assoc, add_sub_cancel_left, pow_two (ad H.L R (Pi.single i 1))]
  exact add_mem (Submodule.smul_mem _ _ (ad_single_mem_homogeneous_circuit h)) (Submodule.smul_mem _ _
    (mul_mem_homogeneous_circuit (ad_single_mem_homogeneous_circuit (S := {H.wt i}) rfl) (ad_single_mem_homogeneous_circuit (S := {H.wt i}) rfl) (by rintro _ rfl _ rfl; exact h')))
theorem mem_circuit_of_sub_one_mem (h0 : 0 ∈ S) (h : g - 1 ∈ HomogeneousMonomialCircuit H R S) : g ∈ HomogeneousMonomialCircuit H R S := sub_add_cancel g 1 ▸ add_mem h (diagonal_mem_of_zero_mem h0 _)
variable (H R) in
def weight_submonoid (C : AddSubmonoid (Fin l → ℤ)) : Submonoid (transform_compatible n R) where
  carrier := {g | SurjectiveParabolicLieEndomorphism H.L g ∧ g ∈ HomogeneousMonomialCircuit H R C}
  one_mem' := ⟨assemble_one_eq_one, diagonal_mem_of_zero_mem (zero_mem C) _⟩
  mul_mem' := fun a b => ⟨a.1.mul b.1, mul_mem_homogeneous_circuit a.2 b.2 fun _ c _ d => add_mem c d⟩
theorem torus_le_weight_submonoid (C) : T H A ≤ weight_submonoid H R C := cubic_splitting_bound fun ν u _ _ => ⟨weight_action_is_lie_automorphism ν u, diagonal_mem_of_zero_mem (zero_mem C) _⟩
theorem PairedRepresentationBounds.unipotent_le_weight_submonoid (γ : PairedRepresentationBounds H R) {C : AddSubmonoid (Fin l → ℤ)} (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ C) : U H A Ψ ≤ weight_submonoid H R C :=
  root_submonoid_le fun i a b c _ => ⟨γ.root_element_lie_automorphism a c, mem_circuit_of_sub_one_mem (zero_mem C) (root_element_sub_one_mem (h i a b) (add_mem (h i a b) (h i a b)) c)⟩
theorem PairedRepresentationBounds.generated_le_weight_submonoid (γ : PairedRepresentationBounds H R) : G H Λ A ≤ weight_submonoid H R Λ.toAddSubmonoid := sup_le (torus_le_weight_submonoid _) (γ.unipotent_le_weight_submonoid fun _ _ a => a)
theorem PairedRepresentationBounds.product_automorphism_of_fixed_vectors (γ : PairedRepresentationBounds H R) (h : g ∈ G H Λ A) : Lie.ProductFieldAutomorphism H.L g :=
  let ⟨g', _, a, b⟩ := γ.exists_right_inverse_mem h; ⟨⟨⟨g, g', a, b⟩, rfl⟩, (γ.generated_le_weight_submonoid h).1⟩
theorem matrix_entry_mem_1 (h2 : IsUnit (2 : A)) (h : g ∈ G H Λ A) (a b) : g a b ∈ A := by
  obtain ⟨g, -, rfl⟩ := (exists_unit_lifting_transform A h2 Λ).ge h; exact (g a b).2
theorem parabolic_mul_root (h : SurjectiveParabolicLieEndomorphism H.L g) (e : ∀ a, a ≠ j → g a i = 0) (a : R) : g * x H i a = x H j (g j i * a) * g := intertwine_root_element (by
  rw [h, ← smul_mul_assoc, ← ad_smul_of_comm_ring]
  congr 2
  ext b
  by_cases f : b = j <;> simp [f, e]) a
theorem exists_diagonal_of_mem (h : t ∈ T H A) : ∃ d, t = diagonal d :=
  (cubic_splitting_bound (M := MonoidHom.mrange (diagonalRingHom (Fin n) R)) (fun _ _ _ _ => ⟨_, rfl⟩) h).imp fun _ a => a.symm
theorem torus_mul_root (h : t ∈ T H A) (i) (a : R) : t * x H i a = x H i (t i i * a) * t :=
  parabolic_mul_root (torus_le_weight_submonoid ⊤ h).1 (fun b e => by obtain ⟨d, rfl⟩ := exists_diagonal_of_mem h; exact diagonal_apply_ne _ e) a
theorem PairedRepresentationBounds.padic_subfield_iff_matrix_identities (γ : PairedRepresentationBounds H R) : g ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν ↔ SurjectiveParabolicLieEndomorphism H.L g ∧ g - 1 ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining Λ ν 0) :=
  have := γ.universal_polynomial_eq_sum (S := Λ) (ν := ν) fun _ a _ b => add_mem a b
  ⟨fun h => this.ge h, fun h => this.le h⟩

theorem SeparatedWeightHypotheses.commute_local_parameter_pow (γ : SeparatedWeightHypotheses H R) (hi : H.wt i ≠ 0) (hj : H.wt j ≠ 0) (e : H.wt i + H.wt j ≠ 0) (a b : R) :
    ∃ y ∈ U H ⊤ {v | ∃ p q : ℕ, v = (p + 1) • H.wt i + (q + 1) • H.wt j}, x H i a * x H j b = x H j b * x H i a * y := by
  obtain ⟨ν, h1, h2⟩ := γ.exists_uniformization_lattice.mat_110 hi hj e
  let S : ℕ → ℕ → Set (Fin l → ℤ) := fun s t => {v | ∃ p q : ℕ, v = (p + s) • H.wt i + (q + t) • H.wt j}
  have k : ∀ s t s' t', ∀ v ∈ S s t, ∀ w ∈ S s' t', v + w ∈ S (s + s') (t + t') := by
    rintro s t s' t' _ ⟨p, q, rfl⟩ _ ⟨p', q', rfl⟩; exact ⟨p + p', q + q', by module⟩
  have z : ∀ s t, ∀ v ∈ S s t, v ∈ S 0 0 := by rintro s t _ ⟨p, q, rfl⟩; exact ⟨p + s, q + t, rfl⟩
  have P : ∀ a : R, x H i a - 1 ∈ HomogeneousMonomialCircuit H R (S 1 0) := root_element_sub_one_mem ⟨0, 0, by module⟩ ⟨1, 0, by module⟩
  have Q : ∀ a : R, x H j a - 1 ∈ HomogeneousMonomialCircuit H R (S 0 1) := root_element_sub_one_mem ⟨0, 0, by module⟩ ⟨0, 1, by module⟩
  have o : (0 : Fin l → ℤ) ∈ S 0 0 := ⟨0, 0, by module⟩
  have e1 : x H i (-a) * x H j (-b) * (x H j b * x H i a) = 1 := by
    rw [mul_assoc, ← mul_assoc (x H j _)]; simp [γ.root_subgroup_add hi, γ.root_subgroup_add hj, root_element_zero]
  refine ⟨x H i (-a) * x H j (-b) * (x H i a * x H j b), unipotent_membership_mono (fun _ _ a => a.1) ((γ.universal_polynomial_eq_sum (S := S 1 1) (ν := ν)
    fun v a w b => k 1 1 0 0 v a w (z _ _ w b)).le ⟨((γ.root_element_lie_automorphism hi _).mul (γ.root_element_lie_automorphism hj _)).mul ((γ.root_element_lie_automorphism hi _).mul (γ.root_element_lie_automorphism hj _)), ?_⟩),
    by rw [← mul_assoc, mul_eq_one_comm.1 e1, one_mul]⟩
  rw [← e1, ← mul_sub, show x H i a * x H j b - x H j b * x H i a =
    (x H i a - 1) * (x H j b - 1) - (x H j b - 1) * (x H i a - 1) by noncomm_ring]
  refine directional_difference_le_succ (mul_mem_homogeneous_circuit (mul_mem_homogeneous_circuit (mem_circuit_of_sub_one_mem o (directional_difference_le_succ (P _) (z _ _))) (mem_circuit_of_sub_one_mem o (directional_difference_le_succ (Q _) (z _ _))) (k 0 0 0 0))
    (sub_mem (mul_mem_homogeneous_circuit (P a) (Q b) (k 1 0 0 1)) (mul_mem_homogeneous_circuit (Q b) (P a) (k 0 1 1 0))) (k 0 0 1 1)) fun v h => ⟨h, ?_⟩
  obtain ⟨p, q, rfl⟩ := h
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_zero]
  positivity
theorem canonical_order_change_frame (h2 : IsUnit (2 : R)) : H.K A = G H ⊤ A := by
  rw [G, T, U, ← Submonoid.closure_union, WeightedLieBasis.K]
  refine congrArg _ (Set.ext fun g => or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨i, a, b, c, h, d, rfl⟩
    exact ⟨i, a, trivial, b, c, by rw [x, ← h2.mul_left_cancel (d.trans (Ring.mul_inverse_cancel _ h2).symm)]⟩
  · rintro ⟨i, a, -, b, c, rfl⟩
    exact ⟨i, a, b, c, _, Ring.mul_inverse_cancel _ h2, rfl⟩

theorem number_field_valuation_condition_holds_1 : siegel_family_number_field_valuation_condition := fun n l H σ => by
  obtain ⟨c, c0, c1, c2⟩ := σ.exists_uniform_factorial_threshold
  refine ⟨c, c0, fun Λ R _ A ok => ?_⟩
  have γ := c2 c le_rfl _ ok.exists_adjoin_coeffs_of_valuation_cover
  have γ' := c2 c le_rfl _ ok.unit'
  refine ⟨canonical_order_change_frame γ'.two, fun g h => ⟨γ'.product_automorphism_of_fixed_vectors h, matrix_entry_mem_1 γ.two h, (γ'.exists_right_inverse_mem h).imp fun _ a => ⟨a.1, a.2.1⟩⟩, fun i hi =>
    ⟨γ'.root_subgroup_add hi, (σ.adj_100 i).imp fun _ a => a.1, fun ν u a => torus_root_commutation ν u i a, fun j hj => ⟨fun e a ha b hb => ?_, fun e => ?_⟩⟩⟩
  · obtain ⟨y, h1, h2⟩ := γ.commute_local_parameter_pow hi hj e ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨_, (map_unipotent_subtype A γ.two _).le ⟨y, h1, rfl⟩, ?_⟩
    have := congrArg A.subtype.mapMatrix h2
    simp only [map_mul, map_matrix_generator _ γ.two] at this
    exact this
  · obtain ⟨m, ν, d⟩ := σ.homogeneous_triple_comparison hi e
    exact ⟨m, ν, Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 d.ne) (c1 d))), d.two,
      d.tendsto_of_flat_valuation_transfer γ'.toPairedRepresentationBounds (γ'.homogeneous_triple_comparison d)⟩

theorem span_power_bound_scales (z : ℤ) (ν) (u : Rˣ) : H.exists_uniform_valuation_bound_of_is_algebraic (z • ν) u = H.exists_uniform_valuation_bound_of_is_algebraic ν (u ^ z) := by
  simp only [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, dotProduct_smul, smul_eq_mul, _root_.zpow_mul]
theorem transform_pow (ν) (u : Rˣ) (c : ℕ) : H.exists_uniform_valuation_bound_of_is_algebraic ν u ^ c = H.exists_uniform_valuation_bound_of_is_algebraic ν (u ^ c) := by
  induction c with
  | zero => simp [endomorphism_product_single]
  | succ c ih => rw [pow_succ, ih, mul_le_pow_add, pow_succ]
theorem SeparatedWeightHypotheses.weight_element_mem_unipotent (γ : SeparatedWeightHypotheses H R) (c : InvariantPolynomialCorrespondence H i j m ν) (hi : H.wt i ∈ Ψ) (hj : H.wt j ∈ Ψ) (u : Rˣ) : H.exists_uniform_valuation_bound_of_is_algebraic ν u ∈ U H ⊤ Ψ := by
  obtain ⟨w, hw⟩ := (γ.homogeneous_triple_comparison c).exists_right_inv
  have := c.tendsto_of_flat_valuation_transfer γ.toPairedRepresentationBounds (γ.homogeneous_triple_comparison c) (w * (2 * u - 2)) 1 u (by rw [← mul_assoc, hw]; ring)
  generalize w * (2 * u - 2) = a at this
  rw [show H.exists_uniform_valuation_bound_of_is_algebraic ν u = x H j (-(1 * u⁻¹.1)) * (x H i a * x H j 1) * x H i (-(a * u⁻¹.1)) by
    simp only [this, ← mul_assoc, γ.root_subgroup_add c.coroot_bracket_basis]; simp [mul_assoc, γ.root_subgroup_add c.specialize_at_vanishing_parameter, root_element_zero]]
  exact mul_mem (mul_mem (root_element_mem c.coroot_bracket_basis hj trivial) (mul_mem (root_element_mem c.specialize_at_vanishing_parameter hi trivial) (root_element_mem c.coroot_bracket_basis hj trivial))) (root_element_mem c.specialize_at_vanishing_parameter hi trivial)
theorem Std.exists_image_pair_of_cartier (σ : Std H) : ∃ V : Matrix (Fin l) (Fin l) ℤ, V.det ≠ 0 ∧
    ∀ k, ∃ i j m, H.wt i = Pi.single k 1 ∧ InvariantPolynomialCorrespondence H i j m (V k) := by
  choose s hs using σ.base.1
  choose j m V c using fun k => σ.lie_compatible_of_orthogonal_splitting (i := s k) (by simp [hs])
  refine ⟨of V, fun e => ?_, fun k => ⟨_, _, _, hs k, c k⟩⟩
  obtain ⟨v, v0, wed_100⟩ := exists_vecMul_eq_zero_iff.2 e
  refine v0 (funext fun k => mul_left_cancel₀ (c k).localized_indicator_weight_sub_eq.ne' ?_)
  have : ∑ k', v k' * (2 * ∑ a, H.wt a ⬝ᵥ V k' * H.wt a k) = 2 * ∑ a, H.wt a ⬝ᵥ (v ᵥ* of V) * H.wt a k := by
    simp only [vecMul_eq_sum, dotProduct_sum, dotProduct_smul, Finset.mul_sum, Finset.sum_mul, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by show _ = 2 * (_ * _ ⬝ᵥ V _ * _); ring
  simp only [(c _).form, hs, wed_100] at this
  simpa [Pi.single_apply, mul_comm] using this
theorem scalar_extension_condition : scalar_extension_condition_1 := fun n l H σ => by
  obtain ⟨c, c0, -, c2⟩ := σ.exists_uniform_factorial_threshold
  obtain ⟨V, v0, hV⟩ := σ.exists_image_pair_of_cartier
  have curve_point_vanishing_of_fiber_hypotheses := Nat.le_mul_of_pos_right c (Int.natAbs_pos.2 v0)
  refine ⟨_, c0.trans_le curve_point_vanishing_of_fiber_hypotheses, fun _ R _ A ok => ?_⟩
  have γ := c2 _ curve_point_vanishing_of_fiber_hypotheses _ ok.exists_adjoin_coeffs_of_valuation_cover
  have γ' := c2 _ curve_point_vanishing_of_fiber_hypotheses _ ok.unit'
  refine ⟨fun g hg => group_generator_induction (p := fun g => ∃ t ∈ T H A, ∃ e ∈ U H A Set.univ, g = t * e) ⟨1, one_mem _, 1, one_mem _, by simp⟩
    ?_ ?_ ((canonical_order_change_frame γ'.two).le hg), fun t ht => ?_⟩
  · rintro t ht _ - ⟨t', a, e, b, rfl⟩
    exact ⟨_, mul_mem ht a, e, b, (mul_assoc _ _ _).symm⟩
  · rintro i hi - a ha _ - ⟨t, b, e, d, rfl⟩
    obtain ⟨t', t1, t2, matrix_submodule_bound_combined⟩ := exists_right_inverse_mem_1 b
    refine ⟨t, b, _, mul_mem (root_element_mem (Ψ := Set.univ) hi trivial (mul_mem (matrix_entry_mem_1 γ.two (mem_group_of_mem_torus (Λ := ⊤) t1) i i) ha)) d, ?_⟩
    rw [← one_mul (x H i a), ← t2, mul_assoc t, torus_mul_root t1, mul_assoc, mul_assoc, ← mul_assoc t', matrix_submodule_bound_combined, one_mul]
  obtain ⟨t, h, rfl⟩ := (map_top_torus_subtype A).ge ht
  refine (map_unipotent_subtype A γ.two _).le ⟨_, ?_, map_pow _ t _⟩
  clear ht
  induction h using Submonoid.closure_induction with
  | one => rw [one_pow]; exact one_mem _
  | mul a b ha hb h1 h2 =>
    obtain ⟨a, rfl⟩ := exists_diagonal_of_mem ha
    obtain ⟨b, rfl⟩ := exists_diagonal_of_mem hb
    rw [(commute_diagonal a b).mul_pow]; exact mul_mem h1 h2
  | mem t h =>
    obtain ⟨ν, u, -, -, rfl⟩ := h
    obtain ⟨e, he⟩ : V.det ∣ (V.det.natAbs : ℤ) := Int.dvd_natAbs.2 dvd_rfl
    rw [transform_pow, pow_mul, ← zpow_natCast, he, mul_comm, _root_.zpow_mul, ← span_power_bound_scales, ← vecMul_one ν, ← vecMul_smul, ← adjugate_mul,
      ← vecMul_vecMul, vecMul_eq_sum]
    generalize (u ^ c) ^ e = z
    refine Finset.sum_induction _ (fun ν => H.exists_uniform_valuation_bound_of_is_algebraic ν z ∈ U H ⊤ Set.univ) (fun a b c d => by rw [← matrix_pow_prod_add_single]; exact mul_mem c d)
      (by simp [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic]) fun k _ => ?_
    obtain ⟨i, j, m, -, d⟩ := hV k
    rw [span_power_bound_scales]; exact γ.weight_element_mem_unipotent (Ψ := Set.univ) d trivial trivial _

end finite_scale_index.growth_subalgebra
