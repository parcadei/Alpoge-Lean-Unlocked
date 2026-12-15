import P.CubicSplittingBound_M23170
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
variable {ν ρ : Fin l → ℤ} {Λ : IntegralLieBracketBasis l} {S S' S'' : Set (Fin l → ℤ)} {g g' u : transform_compatible n R} {y h d : complex_coordinate_condition n R} {k : ℕ}

variable (H R) in
def integer_relation_submodule (S : Set (Fin l → ℤ)) : Submodule R (complex_coordinate_condition n R) where
  carrier := {y | ∀ i, H.wt i ∉ S → y i = 0}
  add_mem' := fun a b i h => by rw [Pi.add_apply, a i h, b i h, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ a i h => by rw [Pi.smul_apply, a i h, smul_zero]
variable (H R) in
def preserves_product_and_polynomial (S : Set (Fin l → ℤ)) : Submonoid (transform_compatible n R) where
  carrier := {g | ∀ y ∈ integer_relation_submodule H R S, g *ᵥ y ∈ integer_relation_submodule H R S}
  one_mem' := fun y a => by rwa [one_mulVec]
  mul_mem' := fun a b y c => by rw [← mulVec_mulVec]; exact a _ (b y c)
theorem single_mem_relation_submodule {b} (e : H.wt b ∈ S) : Pi.single b (1 : R) ∈ integer_relation_submodule H R S := fun _ f => Pi.single_eq_of_ne (fun g => f (by rwa [g])) _
theorem mul_vec_mem_integer_relation (e : ∀ a b, H.wt a ∉ S' → H.wt b ∈ S → g a b = 0) (hy : y ∈ integer_relation_submodule H R S) : g *ᵥ y ∈ integer_relation_submodule H R S' := fun a f =>
  show ∑ b, g a b * y b = 0 from Finset.sum_eq_zero fun b _ => (em _).elim (fun c => mul_eq_zero_of_left (e a b f c) _) fun c => mul_eq_zero_of_right _ (hy b c)
theorem off_diagonal_corner_vanishing : g ∈ preserves_product_and_polynomial H R S ↔ ∀ a b, H.wt a ∉ S → H.wt b ∈ S → g a b = 0 :=
  ⟨fun e a b c f => by simpa using e _ (single_mem_relation_submodule f) a c, fun e _ => mul_vec_mem_integer_relation e⟩
theorem mul_vec_mem_weight_submodule (hg : g ∈ HomogeneousMonomialCircuit H R S) (hy : y ∈ integer_relation_submodule H R S') (e : ∀ v ∈ S, ∀ w ∈ S', v + w ∈ S'') : g *ᵥ y ∈ integer_relation_submodule H R S'' :=
  mul_vec_mem_integer_relation (fun a b c f => hg a b fun t => c (sub_add_cancel (H.wt a) _ ▸ e _ t _ f)) hy
theorem relation_submodule_transfer (S) (y : complex_coordinate_condition n R) : ∃ v ∈ integer_relation_submodule H R S, v - y ∈ integer_relation_submodule H R Sᶜ ∧ ∀ S', y ∈ integer_relation_submodule H R S' → v ∈ integer_relation_submodule H R S' := by
  classical
  exact ⟨fun i => if H.wt i ∈ S then y i else 0, fun i a => if_neg a, fun i a => by simp [not_not.1 a], fun S' a i b => by simp [a i b]⟩
theorem sup_zero_valuation (a : y ∈ integer_relation_submodule H R S) (b : y ∈ integer_relation_submodule H R Sᶜ) : y = 0 := funext fun i => (em _).elim (fun c => b i (not_not.2 c)) (a i)
def subgroup_coefficient_ring (ν : Fin l → ℤ) : Set (Fin l → ℤ) := {v | 0 < v ⬝ᵥ ν}
def PeriodGrowthBounds (ν : Fin l → ℤ) : AddSubmonoid (Fin l → ℤ) where
  carrier := {v | 0 ≤ v ⬝ᵥ ν}
  zero_mem' := (zero_dotProduct ν).ge
  add_mem' := fun {a b} c e => (add_nonneg c e).trans_eq (add_dotProduct a b ν).symm
theorem mem_opposite_coefficient_loci (hg : g ∈ HomogeneousMonomialCircuit H R (PeriodGrowthBounds ν)) : g ∈ preserves_product_and_polynomial H R (subgroup_coefficient_ring ν) ∧ g ∈ preserves_product_and_polynomial H R (subgroup_coefficient_ring (-ν))ᶜ :=
  ⟨fun _ a => mul_vec_mem_weight_submodule hg a fun v b w c => (add_pos_of_nonneg_of_pos b c).trans_eq (add_dotProduct v w ν).symm,
    fun _ a => mul_vec_mem_weight_submodule hg a fun v b w c => by
      have : 0 ≤ v ⬝ᵥ ν := b
      simp only [subgroup_coefficient_ring, Set.mem_compl_iff, Set.mem_setOf_eq, dotProduct_neg, add_dotProduct] at c ⊢; omega⟩
theorem PairedRepresentationBounds.mem_homogeneous_monomial_circuit (γ : PairedRepresentationBounds H R) {A : Subring R} (hu : u ∈ bounded_lattice_pairs_of_mem H Λ A ν) : u ∈ HomogeneousMonomialCircuit H R (PeriodGrowthBounds ν) := (γ.unipotent_le_weight_submonoid (fun _ _ a => a.2.le) hu).2

theorem kronecker_mul_vec_apply_1 (hy : y ∈ integer_relation_submodule H R S) {a} (e : -H.wt a ∉ S) : (scaled_mul_mem_filtration H.L R *ᵥ y) a = 0 := by
  rw [← single_one_dotProduct a (_ *ᵥ _), dot_killing_mul_vec_eq_trace_2]
  exact Finset.sum_eq_zero fun b _ => mul_mem_homogeneous_circuit (S'' := {0}ᶜ) (ad_single_mem_homogeneous_circuit (S := {H.wt a}) rfl) (ad_mem_of_support_subset hy)
    (by rintro _ rfl w c f; exact e (eq_neg_of_add_eq_zero_right f ▸ c)) b b (by simp)
theorem PairedRepresentationBounds.coordinate_eq_zero_of_single_mem_span (γ : PairedRepresentationBounds H R) (hm : SurjectiveParabolicLieEndomorphism H.L g) (e : g * g' = 1) (s : ∀ w, w ∈ S' ↔ -w ∉ S) (k : g' ∈ preserves_product_and_polynomial H R S') : g ∈ preserves_product_and_polynomial H R S := fun y hy => by
  obtain ⟨v, v1, v2, -⟩ := relation_submodule_transfer (H := H) S (g *ᵥ y)
  rwa [← sub_eq_zero.1 (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.scaled_mul_mem_filtration) (a₂ := 0) (funext fun a => ?_) : v - g *ᵥ y = 0)]
  rw [mulVec_zero, Pi.zero_apply]
  by_cases f : -H.wt a ∈ S
  · exact kronecker_mul_vec_apply_1 v2 (not_not.2 f)
  rw [mulVec_sub, Pi.sub_apply, kronecker_mul_vec_apply_1 v1 f, zero_sub, neg_eq_zero, ← single_one_dotProduct a (_ *ᵥ _), ← one_mulVec (Pi.single a (1 : R)), ← e,
    ← mulVec_mulVec, ← vecMul_transpose g, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hm.scaled_mul_mem_filtration e]
  exact Finset.sum_eq_zero fun b _ => (em _).elim (fun c => mul_eq_zero_of_right _ (kronecker_mul_vec_apply_1 hy ((s _).1 c)))
    fun c => mul_eq_zero_of_left (k _ (single_mem_relation_submodule ((s _).2 f)) b c) _

theorem PairedRepresentationBounds.adjoint_remainder_mem (γ : PairedRepresentationBounds H R) (hy : y ∈ integer_relation_submodule H R (arithmetic_function_family_of_intertwining Λ ν k)) : ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν, u - 1 - ad H.L R y ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining Λ ν (k + 1)) := by
  classical
  have hS : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
  let s := Finset.univ.filter fun i => H.wt i ∈ arithmetic_function_family_of_intertwining Λ ν 0
  have h1 : ∀ i ∈ s.toList, H.wt i ∈ arithmetic_function_family_of_intertwining Λ ν 0 := by simp [s]
  have := (γ.exists_linearization_circuit hS h1 0 hy).2
  rw [zero_add, show F H s.toList (0 : complex_coordinate_condition n R) = 1 by simp [F, root_element_zero], ← List.sum_toFinset _ s.nodup_toList,
    Finset.sum_subset (Finset.subset_univ _) fun i _ c => by
      rw [hy i fun a => c (by simpa [s] using ⟨a.1, (Int.natCast_nonneg k).trans_lt a.2⟩), zero_smul], ← adjoint_matrix_eq] at this
  exact ⟨_, γ.padic_subfield_iff_matrix_identities.2 (γ.theta_map_membership hS h1 y).1, this⟩
theorem PairedRepresentationBounds.affine_relation_arithmetic_action (γ : PairedRepresentationBounds H R) (hd : ad H.L R h = diagonal d) (h0 : h ∈ integer_relation_submodule H R {0}) (hu : ∀ a, H.wt a ∈ arithmetic_function_family_of_intertwining Λ ν 0 → IsUnit (d a))
    (hy : y - h ∈ integer_relation_submodule H R (arithmetic_function_family_of_intertwining Λ ν 0)) : ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν, u *ᵥ y = h := by
  have : ∀ k, ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν, u *ᵥ y - h ∈ integer_relation_submodule H R (arithmetic_function_family_of_intertwining Λ ν k) := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, by rwa [one_mulVec]⟩
    | succ k ih =>
      obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := ih
      obtain ⟨w, hw⟩ : ∃ w, u *ᵥ y = h + w := ⟨_, (add_sub_cancel _ _).symm⟩
      rw [hw, add_sub_cancel_left] at mem_subfield_of_algebraic_sequence
      obtain ⟨t, t1, t2⟩ := γ.adjoint_remainder_mem (y := fun a => Ring.inverse (d a) * w a) fun a b => mul_eq_zero_of_right _ (mem_subfield_of_algebraic_sequence a b)
      refine ⟨_, mul_mem t1 u1, ?_⟩
      convert add_mem (mul_vec_mem_weight_submodule t2 h0 (by rintro v a _ rfl; rwa [add_zero])) (mul_vec_mem_weight_submodule (γ.padic_subfield_iff_matrix_identities.1 t1).2 mem_subfield_of_algebraic_sequence fun v a z b =>
        (⟨add_mem a.1 b.1, by have := a.2; have := b.2; rw [add_dotProduct]; push_cast; omega⟩ : _ ∈ arithmetic_function_family_of_intertwining Λ ν (k + 1))) using 1
      rw [← mulVec_mulVec, hw, sub_mulVec _ (ad _ _ _), ad_mul_vec_eq_neg_swap, hd, show diagonal d *ᵥ _ = w from funext fun a => ?_]
      · simp only [sub_mulVec, one_mulVec, mulVec_add]; abel
      by_cases f : H.wt a ∈ arithmetic_function_family_of_intertwining Λ ν k
      · rw [mulVec_diagonal, Ring.mul_inverse_cancel_left _ _ (hu a ⟨f.1, (Int.natCast_nonneg k).trans_lt f.2⟩)]
      · simp [mulVec_diagonal, mem_subfield_of_algebraic_sequence a f]
  obtain ⟨k, hk⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ ν).toNat
  exact (this k).imp fun u a => ⟨a.1, sub_eq_zero.1 (funext fun b => a.2 b fun c => by have := c.2; have := hk b; omega)⟩
theorem SeparatedWeightHypotheses.derivation_frame_base_change (γ : SeparatedWeightHypotheses H R) : ∃ h d : complex_coordinate_condition n R, ad H.L R h = diagonal d ∧ h ∈ integer_relation_submodule H R {0} ∧ (∀ a, H.wt a ≠ 0 → IsUnit (d a)) ∧
    ∀ a b, H.wt a ≠ H.wt b → IsUnit (d a - d b) := by
  obtain ⟨μ, hμ⟩ := γ.sep
  obtain ⟨h, e⟩ := γ.paired_bounds_of_parity_reduction (coefficient_commutator_identity fun k => (μ k : R))
  refine ⟨h, fun a => ((H.wt a ⬝ᵥ μ : ℤ) : R), by simp [← e, coefficient_bound_of_algebraic_independence, dotProduct], fun _ => γ.ultrametric_theta_torsion_criterion (e ▸ coefficient_mem_monomial_circuit _), fun a f => ?_,
    fun a b f => by simpa using hμ a b f⟩
  obtain ⟨b, _, _, c⟩ := γ.exists_uniformization_lattice.lie_compatible_of_orthogonal_splitting f
  have := hμ a b fun t => by have := c.deriv_eq_sub_base_value; rw [← t, c.two] at this; omega
  rw [c.exi_106, neg_dotProduct, sub_neg_eq_add, ← two_mul, Int.cast_mul] at this
  exact isUnit_of_mul_isUnit_right this
theorem SeparatedWeightHypotheses.con_101 (γ : SeparatedWeightHypotheses H R) (hm : SurjectiveParabolicLieEndomorphism H.L g) (e : g * g' = 1) (hs : g ∈ HomogeneousMonomialCircuit H R Λ)
    (lie_bracket_intertwining : ∀ v, ∃ y ∈ integer_relation_submodule H R (subgroup_coefficient_ring ν)ᶜ, g *ᵥ y - v ∈ integer_relation_submodule H R (subgroup_coefficient_ring ν)) (inj : ∀ y ∈ integer_relation_submodule H R (subgroup_coefficient_ring ν)ᶜ, g *ᵥ y ∈ integer_relation_submodule H R (subgroup_coefficient_ring ν) → y = 0) :
    ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν, ∃ u' ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν, u * u' = 1 ∧ u * g ∈ preserves_product_and_polynomial H R (subgroup_coefficient_ring ν)ᶜ ∧ g' * u' ∈ preserves_product_and_polynomial H R (subgroup_coefficient_ring ν)ᶜ := by
  obtain ⟨h, d, hd, h0, d1, d2⟩ := γ.derivation_frame_base_change
  obtain ⟨frame_residual, a1, a2⟩ := lie_bracket_intertwining h
  obtain ⟨y, evr_100, blm_100, def_100⟩ := relation_submodule_transfer (H := H) Λ frame_residual
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := γ.affine_relation_arithmetic_action (y := g *ᵥ y) (Λ := Λ) (ν := ν) hd h0 (fun a f => d1 a (ne_zero_of_mem_transport f)) fun a f => by
    by_cases t : H.wt a ∈ Λ
    · rw [← sub_add_cancel y frame_residual, mulVec_add, add_sub_assoc, Pi.add_apply, a2 a fun c => f ⟨t, c⟩, add_zero]
      exact mul_vec_mem_weight_submodule (S'' := (Λ : Set _)ᶜ) hs blm_100 (fun v c w p q => p ((add_mem_cancel_left c).1 q)) a (not_not.2 t)
    · rw [Pi.sub_apply, mul_vec_mem_weight_submodule hs evr_100 (fun _ p _ q => add_mem p q) a t, h0 a fun c => t (c ▸ zero_mem Λ), sub_zero]
  obtain ⟨u', triple_sub_one_mul_eq_zero, u4, h_loc_20248⟩ := γ.exists_right_inverse u1
  have e1 : g' * u' * (u * g) = 1 := by rw [mul_assoc, ← mul_assoc u', h_loc_20248, one_mul, mul_eq_one_comm.1 e]
  have h_inj_23 : ∀ y ∈ integer_relation_submodule H R (subgroup_coefficient_ring ν)ᶜ, (u * g) *ᵥ y ∈ integer_relation_submodule H R (subgroup_coefficient_ring ν) → y = 0 := fun y a b => inj y a (by
    have := (mem_opposite_coefficient_loci (γ.mem_homogeneous_monomial_circuit triple_sub_one_mul_eq_zero)).1 _ b
    rwa [mulVec_mulVec, ← mul_assoc, h_loc_20248, one_mul] at this)
  have k : g' * u' ∈ preserves_product_and_polynomial H R (subgroup_coefficient_ring ν)ᶜ := off_diagonal_corner_vanishing.2 fun a b p q => by
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := lie_bracket_intertwining (u' *ᵥ Pi.single b 1)
    replace determinant_product_equations_of_fintype := (mem_opposite_coefficient_loci (γ.mem_homogeneous_monomial_circuit u1)).1 _ determinant_product_equations_of_fintype
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, u4, one_mulVec] at determinant_product_equations_of_fintype
    have unit_equation_ratio_height_le : ∀ s, ((u * g) *ᵥ (ad H.L R y *ᵥ z - d b • z)) s = (d s - d b) * ((u * g) *ᵥ z - Pi.single b 1 : complex_coordinate_condition n R) s := fun s => by
      rw [mulVec_sub, ((γ.padic_subfield_iff_matrix_identities.1 u1).1.mul hm).exists_integral_commutator_expansion, ← mulVec_mulVec y, mem_subfield_of_algebraic_sequence, hd, mulVec_smul]
      generalize (u * g) *ᵥ z = t
      by_cases f : s = b <;> simp [f, mulVec_diagonal, sub_mul]
    rw [h_inj_23 _ (sub_mem (mul_vec_mem_weight_submodule (ad_mem_of_support_subset (def_100 _ a1)) map_zeta_ratio_inv_action fun v p w q => by
      simp only [subgroup_coefficient_ring, Set.mem_compl_iff, Set.mem_setOf_eq, add_dotProduct] at p q ⊢; omega) (Submodule.smul_mem _ _ map_zeta_ratio_inv_action))
      fun s f => by rw [unit_equation_ratio_height_le, determinant_product_equations_of_fintype s f, mul_zero], mulVec_zero] at unit_equation_ratio_height_le
    have := congrArg ((g' * u') *ᵥ ·) (sub_eq_zero.1 (sup_zero_valuation determinant_product_equations_of_fintype fun s f =>
      (d2 s b fun t => f (t ▸ q)).mul_right_eq_zero.1 (unit_equation_ratio_height_le s).symm))
    simp only [mulVec_mulVec, e1, one_mulVec] at this
    simpa [map_zeta_ratio_inv_action a p] using (congrFun this a).symm
  refine ⟨u, u1, u', triple_sub_one_mul_eq_zero, u4, fun z a => ?_, k⟩
  obtain ⟨v, v1, v2, -⟩ := relation_submodule_transfer (H := H) (subgroup_coefficient_ring ν)ᶜ ((u * g) *ᵥ z)
  rwa [← sub_eq_zero.1 (h_inj_23 _ (sub_mem (k v v1) a) (by
    rwa [mulVec_sub, mulVec_mulVec, mul_eq_one_comm.1 e1, one_mulVec, ← compl_compl (subgroup_coefficient_ring ν)])), mulVec_mulVec, mul_eq_one_comm.1 e1, one_mulVec]

theorem sum_fun_sum_type (f : Fin n → R) (e : ∀ b, H.wt b ∈ subgroup_coefficient_ring (-ν) → f b = 0) : ∑ b, f b = ∑ b : {b // 0 ≤ H.wt b ⬝ᵥ ν}, f b := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun b => 0 ≤ H.wt b ⬝ᵥ ν) f,
    Finset.sum_eq_zero fun (b : {b // ¬0 ≤ H.wt b ⬝ᵥ ν}) _ => e b (by simpa [subgroup_coefficient_ring] using b.2), add_zero]
theorem o097893 {v : Fin l → ℤ} : v ∉ subgroup_coefficient_ring (-ν) ↔ 0 ≤ v ⬝ᵥ ν := by simp [subgroup_coefficient_ring]
theorem leading_coeff_mul (e : g ∈ preserves_product_and_polynomial H R (subgroup_coefficient_ring (-ν)) ∨ g' ∈ preserves_product_and_polynomial H R (subgroup_coefficient_ring (-ν))ᶜ) : lead H ν (g * g') = lead H ν g * lead H ν g' := by
  rw [lead, lead, lead, ← det_mul]
  exact congrArg _ (Matrix.ext fun a b => sum_fun_sum_type _ fun c f => e.elim (fun e => mul_eq_zero_of_left (off_diagonal_corner_vanishing.1 e _ _ (o097893.2 a.2) f) _)
    fun e => mul_eq_zero_of_right _ (off_diagonal_corner_vanishing.1 e _ _ (not_not.2 f) (o097893.2 b.2)))
theorem measure_difference_le_transform : lead H ν (1 : transform_compatible n R) = 1 := by rw [lead, submatrix_one _ Subtype.val_injective, det_one]
theorem is_unit_lead_of_mul_eq_one (e : g * g' = 1) (f : g ∈ preserves_product_and_polynomial H R (subgroup_coefficient_ring (-ν)) ∨ g ∈ preserves_product_and_polynomial H R (subgroup_coefficient_ring (-ν))ᶜ) : IsUnit (lead H ν g) :=
  f.elim (fun f => IsUnit.of_mul_eq_one _ (by rw [← leading_coeff_mul (Or.inl f), e, measure_difference_le_transform]))
    fun f => IsUnit.of_mul_eq_one_right _ (by rw [← leading_coeff_mul (Or.inr f), mul_eq_one_comm.1 e, measure_difference_le_transform])
theorem lead_map {R' : Type} [CommRing R'] (φ : R →+* R') (g : transform_compatible n R) : φ (lead H ν g) = lead H ν (φ.mapMatrix g) :=
  φ.map_det _
theorem SeparatedWeightHypotheses.exi_138 (γ : SeparatedWeightHypotheses H R) (hm : SurjectiveParabolicLieEndomorphism H.L g) (e : g * g' = 1) (hs : g ∈ HomogeneousMonomialCircuit H R Λ) (hs' : g' ∈ HomogeneousMonomialCircuit H R Λ) (hl : IsUnit (lead H ν g)) :
    ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ (-ν), ∃ u' ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν, ∃ m, Lie.ProductFieldAutomorphism H.L m ∧ g = u * m * u' ∧
      ∀ a b, (H.wt a ⬝ᵥ ν).sign ≠ (H.wt b ⬝ᵥ ν).sign → m a b = 0 := by
  have l1 := (isUnit_iff_isUnit_det _).2 hl
  have exists_square_decomposition_of_quartic : ∀ y ∈ integer_relation_submodule H R (subgroup_coefficient_ring (-ν))ᶜ, ∀ a : {b // 0 ≤ H.wt b ⬝ᵥ ν}, (g *ᵥ y) a = (g.submatrix (fun i : {b // 0 ≤ H.wt b ⬝ᵥ ν} => i.1)
      (fun i : {b // 0 ≤ H.wt b ⬝ᵥ ν} => i.1) *ᵥ fun b => y b) a := fun y p a => sum_fun_sum_type _ fun b f => mul_eq_zero_of_right _ (p b (not_not.2 f))
  obtain ⟨u, u1, u', mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, shifted_commutator_sandwich_eq_zero, mul_106⟩ := γ.con_101 (ν := -ν) hm e hs (fun v => by
      obtain ⟨y, hy⟩ := mulVec_surjective_iff_isUnit.2 l1 fun b => v b
      have p : (fun b => if f : 0 ≤ H.wt b ⬝ᵥ ν then y ⟨b, f⟩ else 0) ∈ integer_relation_submodule H R (subgroup_coefficient_ring (-ν))ᶜ := fun b f => dif_neg (mt o097893.2 f)
      refine ⟨_, p, fun a f => sub_eq_zero.2 ((exists_square_decomposition_of_quartic _ p ⟨a, o097893.1 f⟩).trans ?_)⟩
      rw [show (fun b : {b // 0 ≤ H.wt b ⬝ᵥ ν} => _) = y from funext fun b => dif_pos b.2]
      exact congrFun hy _)
    fun y p q => sup_zero_valuation (fun a f => congrFun (mulVec_injective_of_isUnit l1 (a₁ := fun b => y b) (a₂ := 0) (funext fun b => by
      rw [← exists_square_decomposition_of_quartic y p, mulVec_zero]; exact q b (o097893.2 b.2))) ⟨a, o097893.1 f⟩) p
  have m1 := (γ.padic_subfield_iff_matrix_identities.1 u1).1.mul hm
  have e1 : u * g * (g' * u') = 1 := by rw [mul_assoc, ← mul_assoc g, e, one_mul, triple_sub_one_mul_eq_zero]
  have e2 := mul_eq_one_comm.1 e1
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := γ.coordinate_eq_zero_of_single_mem_span (S := subgroup_coefficient_ring ν) m1 e1 (by simp [subgroup_coefficient_ring]) mul_106
  have scaled_product_le_scaled_sq := γ.coordinate_eq_zero_of_single_mem_span (S := subgroup_coefficient_ring ν) (m1.exi_104 e1) e2 (by simp [subgroup_coefficient_ring]) shifted_commutator_sandwich_eq_zero
  obtain ⟨w, tez_100, w', twm_100, analytic_tensor_entry, connected_invariant_open_comparison, card_orthogonal_set_le⟩ := γ.con_101 (ν := ν) (Λ := Λ) (m1.exi_104 e1) e2
    (mul_mem_homogeneous_circuit hs' (γ.generated_le_weight_submonoid (mem_group_of_mem_valued_subfield mem_subfield_of_algebraic_sequence)).2 fun _ a _ b => add_mem a b) (fun v => by
      obtain ⟨y, a, b, -⟩ := relation_submodule_transfer (H := H) (subgroup_coefficient_ring ν)ᶜ ((u * g) *ᵥ v)
      have := scaled_product_le_scaled_sq _ (compl_compl (subgroup_coefficient_ring ν) ▸ b)
      exact ⟨y, a, by rwa [mulVec_sub, mulVec_mulVec, e2, one_mulVec] at this⟩)
    fun y p q => sup_zero_valuation (by have := ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ q; rwa [mulVec_mulVec, e1, one_mulVec] at this) p
  have dot_product_singleton_words := m1.mul (γ.padic_subfield_iff_matrix_identities.1 twm_100).1
  have invariant_period_coefficient := mul_eq_one_comm.1 analytic_tensor_entry
  have spe_100 : u * g * w' * (w * (g' * u')) = 1 := by rw [mul_assoc, ← mul_assoc w', invariant_period_coefficient, one_mul, e1]
  refine ⟨u', mem_subfield_of_algebraic_sequence, w, tez_100, _, ⟨IsUnit.of_mul_eq_one _ spe_100, dot_product_singleton_words⟩, by
    rw [mul_assoc, mul_assoc, invariant_period_coefficient, mul_one, ← mul_assoc, mul_eq_one_comm.1 triple_sub_one_mul_eq_zero, one_mul], fun a b f => by_contra fun t => f ?_⟩
  have q := fun {S} (k : _ ∈ preserves_product_and_polynomial H R S) (p : H.wt b ∈ S) => (by_contra fun c => t (off_diagonal_corner_vanishing.1 k a b c p) : H.wt a ∈ S)
  have bracket_quadratic_form_le := q card_orthogonal_set_le
  have definable_formula_exists_arrays := q (γ.coordinate_eq_zero_of_single_mem_span (S := subgroup_coefficient_ring (-ν)) dot_product_singleton_words spe_100 (by simp [subgroup_coefficient_ring]) connected_invariant_open_comparison)
  have eva_104 := q (mul_mem ad_mul_vec_eq_inclusion_mul_ad_mul_projection (mem_opposite_coefficient_loci (γ.mem_homogeneous_monomial_circuit twm_100)).1)
  have definable_exists_finite_coefficient_data := q (mul_mem shifted_commutator_sandwich_eq_zero (mem_opposite_coefficient_loci (γ.mem_homogeneous_monomial_circuit twm_100)).2)
  simp only [subgroup_coefficient_ring, Set.mem_compl_iff, Set.mem_setOf_eq, dotProduct_neg] at bracket_quadratic_form_le definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data
  rcases lt_trichotomy (H.wt b ⬝ᵥ ν) 0 with c | c | c
  · rw [Int.sign_eq_neg_one_of_neg c, Int.sign_eq_neg_one_of_neg (by omega)]
  · rw [c, show H.wt a ⬝ᵥ ν = 0 by omega]
  · rw [Int.sign_eq_one_of_pos c, Int.sign_eq_one_of_pos (eva_104 c)]
theorem PairedRepresentationBounds.is_unit_lead_of_sign_blocks (γ : PairedRepresentationBounds H R) {A : Subring R} {u' m : transform_compatible n R} (hu : u ∈ bounded_lattice_pairs_of_mem H Λ A (-ν)) (hu' : u' ∈ bounded_lattice_pairs_of_mem H Λ A ν) (hm : IsUnit m)
    (e : ∀ a b, (H.wt a ⬝ᵥ ν).sign ≠ (H.wt b ⬝ᵥ ν).sign → m a b = 0) : IsUnit (lead H ν (u * m * u')) := by
  have shifted_commutator_sandwich_eq_zero := (mem_opposite_coefficient_loci (γ.mem_homogeneous_monomial_circuit hu)).1
  have mul_106 := (mem_opposite_coefficient_loci (γ.mem_homogeneous_monomial_circuit hu')).2
  rw [leading_coeff_mul (Or.inr mul_106), leading_coeff_mul (Or.inl shifted_commutator_sandwich_eq_zero)]
  exact ((is_unit_lead_of_mul_eq_one (γ.exists_right_inverse hu).choose_spec.2.1 (Or.inl shifted_commutator_sandwich_eq_zero)).mul (is_unit_lead_of_mul_eq_one hm.exists_right_inv.choose_spec (Or.inl
    (off_diagonal_corner_vanishing.2 fun a b p q => e a b fun t => (o097893.1 p).not_gt (Int.sign_eq_neg_one_iff_neg.1 (t.trans
      (Int.sign_eq_neg_one_of_neg (by simpa [subgroup_coefficient_ring] using q)))))))).mul (is_unit_lead_of_mul_eq_one (γ.exists_right_inverse hu').choose_spec.2.1 (Or.inr mul_106))

theorem adjoint_eq_diagonal_1 (hy : y ∈ integer_relation_submodule H R {0}) : ad H.L R y = diagonal fun a => ∑ i, y i * H.L.c i a a := by
  ext a b
  by_cases e : a = b
  · simp [e, ad, Matrix.sum_apply]
  rw [diagonal_apply_ne _ e, ad, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun i _ => (em (H.wt i = 0)).elim (fun f => ?_) fun f => by simp [hy i f]
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 (H.is_cartan_of_double_bracket i b f)
  simp [show H.L.c i a b = 0 by simpa [coeff_derivative_recurrence, e] using (congrFun hz a).symm]
theorem PairedRepresentationBounds.mul_vec_apply_of_weight_zero (γ : PairedRepresentationBounds H R) (hu : u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν) (hy : y ∈ integer_relation_submodule H R {0}) {a} (e : H.wt a = 0) : (u *ᵥ y) a = y a := by
  simpa [sub_mulVec, sub_eq_zero] using mul_vec_mem_weight_submodule (γ.padic_subfield_iff_matrix_identities.1 hu).2 hy (by rintro v b _ rfl; rwa [add_zero]) a fun c => ne_zero_of_mem_transport c e
theorem SeparatedWeightHypotheses.symplectic_phase_eq (γ : SeparatedWeightHypotheses H R) {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (r : ∀ a, H.wt a ≠ 0 → H.wt a ⬝ᵥ ρ ≠ 0)
    (hm : SurjectiveParabolicLieEndomorphism H.L g) (e : g * g' = 1) (hs : g ∈ HomogeneousMonomialCircuit H R Λ) (hs' : g' ∈ HomogeneousMonomialCircuit H R Λ) (h1 : φ.mapMatrix g = 1) :
    ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ (-ρ), ∃ u' ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ, ∃ m, Lie.ProductFieldAutomorphism H.L m ∧ g = u * m * u' ∧ m ∈ HomogeneousMonomialCircuit H R {0} := by
  obtain ⟨u, u1, w, tez_100, m, m1, rfl, dot_product_singleton_words⟩ := γ.exi_138 (ν := ρ) hm e hs hs' (isUnit_of_map_unit φ _ (by rw [lead_map, h1, measure_difference_le_transform]; exact isUnit_one))
  refine ⟨u, u1, w, tez_100, m, m1, rfl, fun a b f => ?_⟩
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.derivation_frame_base_change
  obtain ⟨w', twm_100, analytic_tensor_entry, -⟩ := γ.exists_right_inverse tez_100
  have h2 : m *ᵥ h ∈ integer_relation_submodule H R {0} := mul_vec_mem_integer_relation (fun a b p q => dot_product_singleton_words a b (by simpa [show H.wt b = 0 from q] using r a p)) h0
  have h3 : ∀ i, φ ((m *ᵥ h) i) = φ (h i) := fun i => (em (H.wt i = 0)).elim (fun c => by
    rw [← γ.mul_vec_apply_of_weight_zero u1 h2 c, ← γ.mul_vec_apply_of_weight_zero twm_100 h0 c, mulVec_mulVec, ← mul_one (u * m), ← analytic_tensor_entry, ← mul_assoc, ← mulVec_mulVec,
      φ.map_mulVec, ← φ.mapMatrix_apply, h1, one_mulVec, Function.comp]) fun c => by rw [h2 i c, h0 i c]
  have h4 := congrFun₂ (m1.2 h) a b
  rw [adjoint_eq_diagonal_1 h2, hd, mul_diagonal, diagonal_mul, mul_comm, eq_comm, ← sub_eq_zero, ← sub_mul] at h4
  refine (isUnit_of_map_unit φ _ ?_).mul_right_eq_zero.1 h4
  convert (d2 a b (sub_ne_zero.1 f)).map φ using 1
  simp only [map_sub, congrFun (diagonal_injective (hd.symm.trans (adjoint_eq_diagonal_1 h0))) a, map_sum, map_mul, h3]

end finite_scale_index.growth_subalgebra
