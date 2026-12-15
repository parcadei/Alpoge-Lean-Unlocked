import P.FiniteRelationWitnesses_M03304
import P.AlgebraicIndependentOfAdjoinEqTop_M38827

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.weight_submonoid.PolynomialDescent
open Matrix finite_scale_index.N finite_scale_index.N.IntermediateFieldIntegrality_2 SiegelGeometry.scalar_extension_condition_1
open Finsupp (degree single)

theorem determinant_bound_of_sum_mul {A : Type} [CommRing A] {Φ : ℕ → A → Prop} {n e : ℕ} (one : Φ 0 1)
    (mul : ∀ {e e' f g}, Φ e f → Φ e' g → Φ (e + e' + 1) (f * g)) (neg : ∀ {e f}, Φ e f → Φ e (-f))
    (sum : ∀ {e} {f : Equiv.Perm (Fin n) → A}, (∀ σ, Φ e (f σ)) → Φ (e + 1) (∑ σ, f σ)) {M : Matrix (Fin n) (Fin n) A}
    (h : ∀ i j, Φ e (M i j)) : Φ ((e + 1) * n + 1) M.det := by
  have : ∀ (f : Fin n → Fin n) (s : Finset (Fin n)), Φ ((e + 1) * s.card) (∏ i ∈ s, M (f i) i) := fun f s => by
    induction s using Finset.induction_on with
    | empty => exact one
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_comm (M _ _)]; exact mul ih (h _ _)
  rw [det_apply]
  refine sum fun σ => ?_
  have := this σ Finset.univ
  rw [Finset.card_fin] at this
  rcases Int.units_eq_one_or σ.sign with c | c <;> rw [c]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]
    exact neg this
variable {k : IntermediateField ℚ ℂ} {D E e e' m n : ℕ}
theorem card_perm_le_of_factorial_le (h : n.factorial ≤ D) : (Finset.univ : Finset (Equiv.Perm (Fin n))).card ≤ D := by
  rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
theorem det_height_growth_bound (hD : n.factorial ≤ D) {M : Matrix (Fin n) (Fin n) ℂ} (h : ∀ i j, HeightGrowthBounds k (D ^ e) (M i j)) :
    HeightGrowthBounds k (D ^ ((e + 1) * n + 1)) M.det :=
  determinant_bound_of_sum_mul (Φ := fun e => HeightGrowthBounds k (D ^ e)) (height_growth_one one_pos) (fun h h' => HeightGrowthBounds.le (pow_add D _ _ ▸ h.mul h')
    (n.factorial_pos.trans_le hD) (Nat.le_succ _)) HeightGrowthBounds.exi_106 (fun h => height_growth_bounds_sum (fun σ _ => h σ) (card_perm_le_of_factorial_le hD)) h
theorem exists_uniform_height_growth_bounds {S : Set ℂ} (hS : S.Finite) (h : ∀ a ∈ S, is_dependent_over_set a) : ∃ (k : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ k) (D : ℕ),
    0 < D ∧ ∀ a ∈ S, HeightGrowthBounds k D a := by
  haveI := hS.to_subtype
  haveI fd := IntermediateField.finiteDimensional_adjoin fun a ha => (h a ha).isIntegral
  obtain ⟨D, h0, h1⟩ := exists_uniform_height_bound hS.toFinset fun a ha => IntermediateField.subset_adjoin ℚ S (hS.mem_toFinset.1 ha)
  exact ⟨_, fd, D, h0, fun a ha => h1 a (hS.mem_toFinset.2 ha)⟩

variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} {R : PointedDifferentialAlgebra A N} {f g : A}
theorem transform_linear_form_eq (R : PointedDifferentialAlgebra A N) (w : List (Fin N)) : IsLinearMap ℂ (R.exists_glued_residue_data w) := by
  induction w with
  | nil => exact R.ev.toLinearMap.isLinear
  | cons a w ih => exact ((ih.mk' _).comp (R.d a).toLinearMap).isLinear
theorem glued_residue_data_sum {J : Type} (w : List (Fin N)) (s : Finset J) (f : J → A) : R.exists_glued_residue_data w (∑ j ∈ s, f j) = ∑ j ∈ s, R.exists_glued_residue_data w (f j) :=
  map_sum ((transform_linear_form_eq R w).mk' _) f s
theorem coeff_product_leibniz (w : List (Fin N)) : ∀ {f g : A}, (∀ u v, u.length + v.length = w.length → HeightGrowthBounds k E (R.exists_glued_residue_data u f * R.exists_glued_residue_data v g)) →
    HeightGrowthBounds k (E * 2 ^ w.length) (R.exists_glued_residue_data w (f * g)) := by
  induction w with
  | nil => exact fun h => by simpa [PointedDifferentialAlgebra.exists_glued_residue_data] using h [] [] rfl
  | cons a w ih =>
    intro f g h
    rw [PointedDifferentialAlgebra.exists_glued_residue_data, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g, (transform_linear_form_eq R w).map_add, List.length_cons, pow_succ, ← mul_assoc]
    exact (ih fun u v c => h u (a :: v) (congrArg (· + 1) c)).add
      (ih fun u v c => h (a :: u) v ((Nat.succ_add _ _).trans (congrArg (· + 1) c))) le_rfl
theorem differential_transition_mul (h : R.Flat m f) (g : A) : R.Flat m (f * g) := fun w hw => by
  have := (coeff_product_leibniz (R := R) (k := ⊤) (E := 0) (g := g) w fun u v c => by rw [h u (by omega), zero_mul]; exact height_growth_zero).2.2 (.refl ℂ)
  simpa using this
def DifferentialHeightData (k : IntermediateField ℚ ℂ) (R : PointedDifferentialAlgebra A N) (δ m D : ℕ) (f : A) : Prop :=
  ∀ w, w.length ≤ m → HeightGrowthBounds k (D * δ ^ (2 * w.length - 1)) (R.exists_glued_residue_data w f)
variable {δ : ℕ}
theorem DifferentialHeightData.le (h : DifferentialHeightData k R δ m (D ^ e) f) (h0 : 0 < D) (h1 : 0 < δ) (he : e ≤ e') : DifferentialHeightData k R δ m (D ^ e') f :=
  fun w hw => (h w hw).up (mul_dvd_mul_right (pow_dvd_pow D he) _) (by positivity)
theorem DifferentialHeightData.mul (h : DifferentialHeightData k R δ m (D ^ e) f) (h' : DifferentialHeightData k R δ m (D ^ e') g) (h0 : 0 < D) (h1 : 0 < δ) (h2 : 2 ^ m ∣ D) :
    DifferentialHeightData k R δ m (D ^ (e + e' + 1)) (f * g) := fun w hw =>
  (coeff_product_leibniz (E := D ^ (e + e') * δ ^ (2 * w.length - 1)) w fun u v c => ((h u (by omega)).mul (h' v (by omega))).up (by
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
    exact mul_dvd_mul_left _ (pow_dvd_pow δ (by omega))) (by positivity)).up (by
    rw [pow_succ, mul_right_comm _ D]
    exact mul_dvd_mul_left _ ((pow_dvd_pow 2 hw).trans h2)) (by positivity)
theorem DifferentialHeightData.exi_106 (h : DifferentialHeightData k R δ m D f) : DifferentialHeightData k R δ m D (-f) := fun w hw => (transform_linear_form_eq R w).map_neg f ▸ (h w hw).exi_106
theorem DifferentialHeightData.add (h : DifferentialHeightData k R δ m D f) (h' : DifferentialHeightData k R δ m D g) (h2 : 2 ≤ E) : DifferentialHeightData k R δ m (D * E) (f + g) := fun w hw => by
  rw [(transform_linear_form_eq R w).map_add, mul_right_comm]
  exact (h w hw).add (h' w hw) h2
theorem differential_height_block_diagonal {J : Type} {s : Finset J} {f : J → A} (h : ∀ j ∈ s, DifferentialHeightData k R δ m D (f j)) (hs : s.card ≤ E) :
    DifferentialHeightData k R δ m (D * E) (∑ j ∈ s, f j) := fun w hw => by
  rw [glued_residue_data_sum, mul_right_comm]
  exact height_growth_bounds_sum (fun j hj => h j hj w hw) hs
theorem DifferentialHeightData.smul {c : ℂ} (h : DifferentialHeightData k R δ m D f) (hc : HeightGrowthBounds k E c) : DifferentialHeightData k R δ m (E * D) (c • f) := fun w hw => by
  rw [(transform_linear_form_eq R w).map_smul, mul_assoc]
  exact hc.mul (h w hw)
theorem differential_height_constant {c : ℂ} (hc : HeightGrowthBounds k D c) : DifferentialHeightData k R δ m D (algebraMap ℂ A c) := fun
  | [], _ => by simpa [PointedDifferentialAlgebra.exists_glued_residue_data] using hc
  | a :: w, _ => by rw [PointedDifferentialAlgebra.exists_glued_residue_data, Derivation.map_algebraMap, (transform_linear_form_eq R w).map_zero]; exact height_growth_zero
theorem differential_height_of_entry_bound : DifferentialHeightData k R δ m (D ^ 0) 1 := by simpa using differential_height_constant (R := R) (height_growth_one (k := k) one_pos)
theorem DifferentialHeightData.pow (h : DifferentialHeightData k R δ m (D ^ e) f) (h0 : 0 < D) (h1 : 0 < δ) (h2 : 2 ^ m ∣ D) (j : ℕ) :
    DifferentialHeightData k R δ m (D ^ ((e + 1) * j)) (f ^ j) := by
  induction j with
  | zero => exact pow_zero f ▸ differential_height_of_entry_bound
  | succ j ih => exact pow_succ f j ▸ ih.mul h h0 h1 h2
theorem fixed_or_fixed_iff_ad_eigenvalue : DifferentialHeightData k R 1 m D f ↔ ∀ w, w.length ≤ m → HeightGrowthBounds k D (R.exists_glued_residue_data w f) := by simp only [DifferentialHeightData, one_pow, mul_one]
theorem differential_height_bound_of_family [FiniteDimensional ℚ k] {ι : Type} {G : ι → A} (h : f ∈ Subring.closure (Set.range G ∪ algebraMap ℂ A '' k)) :
    ∃ D₀ e, 0 < D₀ ∧ ∀ D δ m, D₀ ∣ D → 2 ^ m ∣ D → 2 ≤ D → 0 < δ → (∀ t, DifferentialHeightData k R δ m D (G t)) → DifferentialHeightData k R δ m (D ^ e) f := by
  induction h using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨t, rfl⟩ | ⟨c, hc, rfl⟩ := hx
    · exact ⟨1, 1, one_pos, fun D _ _ _ _ _ _ h => (pow_one D).symm ▸ h t⟩
    · obtain ⟨D₀, h0, h1⟩ := exists_uniform_height_bound {c} fun a ha => Finset.mem_singleton.1 ha ▸ hc
      exact ⟨D₀, 1, h0, fun D _ _ h _ _ _ _ => differential_height_constant ((h1 c (Finset.mem_singleton_self c)).up (h.trans (by simp)) (by positivity))⟩
  | zero => exact ⟨1, 0, one_pos, fun _ _ _ _ _ _ _ _ w _ => (transform_linear_form_eq R w).map_zero ▸ height_growth_zero⟩
  | one => exact ⟨1, 0, one_pos, fun _ _ _ _ _ _ _ _ => differential_height_of_entry_bound⟩
  | neg x _ ih => exact ih.imp fun _ ih => ih.imp fun _ ih => ⟨ih.1, fun D δ m a b c d h => (ih.2 D δ m a b c d h).exi_106⟩
  | add x y _ _ ih ih' =>
    obtain ⟨D₀, e, h0, h1⟩ := ih
    obtain ⟨D₁, e', h2, h3⟩ := ih'
    exact ⟨D₀ * D₁, e + e' + 1, by positivity, fun D δ m a b c d h => ((h1 D δ m (dvd_of_mul_right_dvd a) b c d h).le (by omega) d
      le_self_add).add ((h3 D δ m (dvd_of_mul_left_dvd a) b c d h).le (by omega) d le_add_self) c⟩
  | mul x y _ _ ih ih' =>
    obtain ⟨D₀, e, h0, h1⟩ := ih
    obtain ⟨D₁, e', h2, h3⟩ := ih'
    exact ⟨D₀ * D₁, e + e' + 1, by positivity, fun D δ m a b c d h => (h1 D δ m (dvd_of_mul_right_dvd a) b c d h).mul
      (h3 D δ m (dvd_of_mul_left_dvd a) b c d h) (by omega) d b⟩
theorem aeval_mem_of_rat_mem {ι : Type} {G : ι → A} {S : Subring A} {P : MvPolynomial ι ℂ} (h : ∀ c ∈ P.coeffs, algebraMap ℂ A c ∈ S)
    (h' : ∀ t, G t ∈ S) : MvPolynomial.aeval G P ∈ S := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun ν hν => mul_mem (h _ (MvPolynomial.coeff_mem_coeffs ν (MvPolynomial.mem_support_iff.1 hν)))
    (prod_mem fun t _ => pow_mem (h' t) _)
theorem exists_eventual_affine_exponent (Λ : Fin N → ℂ) (w : List (Fin N)) : ∃ ν, degree ν = w.length ∧ (w.map Λ).prod = compare_compatible_matrix_images Λ ν := by
  induction w with
  | nil => exact ⟨0, rfl, rfl⟩
  | cons a w ih => exact ih.elim fun ν h => ⟨ν + single a 1, by rw [degree_add_single_one, h.1]; rfl, by
      rw [monomial_add_single_1, ← h.2, List.map_cons, List.prod_cons, mul_comm]⟩
theorem height_growth_sum_mul {J : Type} [Fintype J] {c x : J → ℂ} (hc : ∀ j, HeightGrowthBounds k (D ^ e) (c j)) (hx : ∀ j, HeightGrowthBounds k (E * D ^ e') (x j))
    (blo_104 : Fintype.card J ≤ D) : HeightGrowthBounds k (E * D ^ (e + e' + 1)) (∑ j, c j * x j) := by
  rw [pow_succ, pow_add, ← mul_assoc, mul_left_comm]
  exact height_growth_bounds_sum (fun j _ => (hc j).mul (hx j)) blo_104
theorem inv_row_sum_eq_of_mul_vec {B : transform_compatible n ℂ} (h : B.det ≠ 0) {x y : Fin n → ℂ} (e : B *ᵥ x = y) (r : Fin n) : ∑ s, B⁻¹ r s * y s = x r := by
  show (B⁻¹ *ᵥ y) r = _
  rw [← e, mulVec_mulVec, nonsing_inv_mul _ h.isUnit, one_mulVec]

theorem polynomial_degree_property_1 : polynomial_valuation_condition_23 := by
  intro A _ _ N R ι _ n G b b' P Q l Λ h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582
  have co : ∀ {P : MvPolynomial ι ℂ}, (∀ ν, is_dependent_over_set (P.coeff ν)) → ∀ c ∈ P.coeffs, is_dependent_over_set c := fun h c hc =>
    (MvPolynomial.mem_coeffs_iff.1 hc).elim fun ν e => e.2 ▸ h ν
  obtain ⟨J, blo_104⟩ : ∃ J : ι → Fin n → ℂ, ∀ t r, R.ev (MvPolynomial.aeval G (Q t r)) = J t r := ⟨_, fun _ _ => rfl⟩
  have complex_sequence_estimate : ∀ t r, is_dependent_over_set (J t r) := fun t r => blo_104 t r ▸ mem_algebraicClosure_iff.1 (aeval_mem_of_rat_mem
    (S := (algebraicClosure ℚ ℂ).toSubring.comap R.ev.toRingHom) (fun c hc => mem_algebraicClosure_iff.2
      ((congrArg is_dependent_over_set (R.ev.commutes c)).mpr (co (fun ν => (h1 ν).2 t r) c hc))) fun t => mem_algebraicClosure_iff.2 (h4 t))
  obtain ⟨k, fd, D₀, s0, s1⟩ := exists_uniform_height_growth_bounds (S := (P.coeffs ∪ ⋃ t, ⋃ r, insert (J t r) (Q t r).coeffs) ∪ (insert l (Set.range Λ) ∪
    ((⋃ a, Set.range fun r => R.exists_glued_residue_data [a] (G (b r))) ∪ Set.range fun t => R.ev (G t)))) (Set.toFinite _) (by
      simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_iUnion, Set.forall_mem_insert, Set.forall_mem_range]
      exact ⟨⟨co fun ν => (h1 ν).1, complex_sequence_estimate, fun t r => co fun ν => (h1 ν).2 t r⟩, ⟨h2, fun a => (h3 a).1⟩, fun a => (h3 a).2, h4⟩)
  simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_iUnion, Set.forall_mem_insert, Set.forall_mem_range] at s1
  obtain ⟨⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩, ⟨determinant_product_equations_of_pos, det_102⟩, dominates_ackermann_of_graded_generators, inv_seven_mem_valuation_subring⟩ := s1
  obtain ⟨F, f1, f2⟩ : ∃ F : Option (ι × Fin n) → A, (∀ o, R.ev (F o) = 0 ∧
      F o ∈ Subring.closure (Set.range G ∪ algebraMap ℂ A '' k)) ∧ ∀ a t, R.d a (G t) = ∑ r, J t r • R.d a (G (b r)) +
        ∑ o : Option (Fin n), F (o.map (t, ·)) * R.d a (G (o.elim t b)) := by
    have c1 : ∀ c ∈ k, algebraMap ℂ A c ∈ Subring.closure (Set.range G ∪ algebraMap ℂ A '' k) := fun c h =>
      Subring.subset_closure (.inr ⟨c, h, rfl⟩)
    have c2 : ∀ t, G t ∈ Subring.closure (Set.range G ∪ algebraMap ℂ A '' k) := fun t => Subring.subset_closure (.inl ⟨t, rfl⟩)
    refine ⟨fun o => o.elim (1 - MvPolynomial.aeval G P) fun p => MvPolynomial.aeval G (Q p.1 p.2) - algebraMap ℂ A (J p.1 p.2),
      Option.rec ⟨by simp only [Option.elim, map_sub, map_one, h5, sub_self], sub_mem (one_mem _) (aeval_mem_of_rat_mem (fun c h => c1 c (s1 c h).1) c2)⟩
        fun p => ⟨(map_sub _ _ _).trans (sub_eq_zero.2 ((blo_104 _ _).trans (R.ev.commutes _).symm)),
          sub_mem (aeval_mem_of_rat_mem (fun c h => c1 c (mul_vec_eq_zero_of_det_ne_zero _ _ c h).1) c2) (c1 _ (s2 _ _).1)⟩, fun a t => ?_⟩
    simp only [Fintype.sum_option, Option.map, Option.elim, sub_mul, Finset.sum_sub_distrib, ← abv_100, Algebra.smul_def]
    ring
  choose d e d0 d1 using fun o => differential_height_bound_of_family (R := R) (f1 o).2
  obtain ⟨e', he⟩ := Finite.exists_le e
  have d2 := Finset.prod_pos fun o (_ : o ∈ Finset.univ) => d0 o
  have d3 := fun o => Finset.dvd_prod_of_mem d (Finset.mem_univ o)
  generalize ∏ o, d o = D₁ at d2 d3
  obtain ⟨c, hc⟩ : Int_100 fun M => (D₀ * D₁ * (n + 2).factorial + M) * (((M + 2 + 1) * n + 1) * (4 * Module.finrank ℚ k + 1) *
    (M + 1) ^ N + 1) * (((M + 2 + 1) * n + e' + 9) * (2 * M) + 1) := by pb
  refine ⟨k, c, fd, fun M₀ => ?_⟩
  have m1 : M₀ ≤ M₀ + 2 ∧ 2 ≤ M₀ + 2 := by omega
  generalize M₀ + 2 = M at m1
  have n1 : ∀ D, D₀ ∣ D → 2 ≤ D → ∀ ν ∈ uniform_arithmetic_bounds N M, ∀ r s, HeightGrowthBounds k (D ^ (M + 2))
      (((l * compare_compatible_matrix_images Λ ν) • (1 : transform_compatible n ℂ) - of fun r s => J (b' r) s) r s) := fun D a1 a2 ν hν r s => by
    rw [Matrix.sub_apply, sub_eq_add_neg, Matrix.smul_apply, Matrix.one_apply]
    refine HeightGrowthBounds.add (D := D ^ (M + 1)) ?_ ((s2 _ _).exi_106.up (a1.trans (dvd_pow_self D M.succ_ne_zero)) (by positivity)) a2
    split_ifs
    · rw [smul_eq_mul, mul_one, mul_comm]
      exact ((monomial_height_bound (fun a => (det_102 a).up a1 (by omega)) ν).le (by omega) (transfer_mem_product_iff.1 hν)).mul (determinant_product_equations_of_pos.up a1 (by omega))
    · rw [smul_zero]
      exact height_growth_zero
  have power_growth_estimate_of_le_pow : ∀ D, D₀ * D₁ * (n + 2).factorial * 2 ^ M ∣ D → 0 < D →
      D₀ ∣ D ∧ D₁ ∣ D ∧ 2 ^ M ∣ D ∧ n + 2 ≤ D ∧ n.factorial ≤ D := fun D a1 a2 =>
    have a3 := dvd_of_mul_right_dvd a1
    have le_one_sub_inv_mul := Nat.le_of_dvd a2 (dvd_of_mul_left_dvd a3)
    ⟨dvd_of_mul_right_dvd (dvd_of_mul_right_dvd a3), dvd_of_mul_left_dvd (dvd_of_mul_right_dvd a3), dvd_of_mul_left_dvd a1,
      (Nat.self_le_factorial _).trans le_one_sub_inv_mul, (Nat.factorial_le le_self_add).trans le_one_sub_inv_mul⟩
  have polynomial_bound_by_sixth_power := power_growth_estimate_of_le_pow _ dvd_rfl (by positivity)
  obtain ⟨D, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := exists_uniform_inverse_height_bound (uniform_arithmetic_bounds N M) (by positivity) (fun ν hν => det_height_growth_bound polynomial_bound_by_sixth_power.2.2.2.2
    (n1 _ polynomial_bound_by_sixth_power.1 (le_add_self.trans polynomial_bound_by_sixth_power.2.2.2.1) ν hν)) card_le_valuation_sublevel_card
  obtain ⟨g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ := power_growth_estimate_of_le_pow D e1 e2
  have eight_mul_sq_le_add_three_cube : ∀ ν ∈ uniform_arithmetic_bounds N M, ∀ r s, HeightGrowthBounds k (D ^ ((M + 2 + 1) * n + 1 + 1))
      (((l * compare_compatible_matrix_images Λ ν) • (1 : transform_compatible n ℂ) - of fun r s => J (b' r) s)⁻¹ r s) := fun ν hν r s => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, mul_comm (_⁻¹ : ℂ), adjugate_apply]
    refine (det_height_growth_bound polynomial_bound_of_joint_filtration fun i j => ?_).mul (finite_prime_condition_of_max_valuation_diff ν hν)
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [height_growth_one (by positivity), height_growth_zero, n1 D g1 (by omega) ν hν i j]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = D ^ ((M + 2 + 1) * n + e' + 9) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have main : ∀ m ≤ M, ∀ t, DifferentialHeightData k R δ m D (G t) := fun m => by
    induction m with
    | zero => exact fun _ t w hw => List.length_eq_zero_iff.1 (Nat.le_zero.1 hw) ▸ (inv_seven_mem_valuation_subring t).up (g1.mul_right _) (by positivity)
    | succ m ih =>
    intro hm t w hw
    replace ih := ih (by omega)
    obtain hw | hw := (Nat.le_succ_iff.1 hw)
    · exact ih t w hw
    obtain ⟨a, w, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
    obtain rfl : w.length = m := Nat.succ_injective hw
    have determinant_bounds_of_local_subgroups := (pow_dvd_pow 2 (Nat.le_of_succ_le hm)).trans lift_compatibility_of_intertwining
    have mixed_anticommutator_eq_scaled_delta : ∀ t, HeightGrowthBounds k (δ ^ (2 * w.length) * D ^ (e' + 3)) (R.exists_glued_residue_data (a :: w) (G t) - ∑ r, J t r * R.exists_glued_residue_data (a :: w) (G (b r))) := fun t => by
      rw [PointedDifferentialAlgebra.exists_glued_residue_data, f2, (transform_linear_form_eq R w).map_add, glued_residue_data_sum, glued_residue_data_sum]
      simp only [(transform_linear_form_eq R w).map_smul, smul_eq_mul, PointedDifferentialAlgebra.exists_glued_residue_data]
      rw [add_sub_cancel_left, pow_succ, ← mul_assoc]
      refine height_growth_bounds_sum (fun o _ => (coeff_product_leibniz (E := δ ^ (2 * w.length) * D ^ (e' + 1)) w fun u v c => ?_).up
        (by rw [pow_succ D (e' + 1), ← mul_assoc]; exact mul_dvd_mul_left _ determinant_bounds_of_local_subgroups) (by positivity)) (by simp; omega)
      cases u with
      | nil => rw [PointedDifferentialAlgebra.exists_glued_residue_data, (f1 _).1, zero_mul]; exact height_growth_zero
      | cons a' u =>
        rw [List.length_cons] at c
        refine (((d1 _ D δ _ ((d3 _).trans g2) determinant_bounds_of_local_subgroups (by omega) δ0 ih).le e2 δ0 (he _) (a' :: u) (by simp; omega)).mul
          (ih _ (a :: v) (by simp; omega))).up (dvd_of_eq ?_) (by positivity)
        rw [mul_mul_mul_comm, ← pow_add δ, mul_comm, List.length_cons, List.length_cons]
        exact congrArg (δ ^ · * _) (by omega)
    have y2 : ∀ r, HeightGrowthBounds k (δ ^ (2 * w.length) * D ^ ((M + 2 + 1) * n + 1 + 1 + (e' + 3) + 1)) (R.exists_glued_residue_data (a :: w) (G (b r))) := fun r => by
      cases w with
      | nil => exact (dominates_ackermann_of_graded_generators a r).up ((g1.trans (dvd_pow_self D (Nat.succ_ne_zero _))).mul_left _) (by positivity)
      | cons a' w =>
        obtain ⟨ν, v1, v2⟩ := exists_eventual_affine_exponent Λ (a :: a' :: w)
        have v3 := h_loc_9582 (a :: a' :: w) (by simp)
        simp only [blo_104, v2] at v3
        refine (congrArg _ (inv_row_sum_eq_of_mul_vec v3 (x := fun r => R.exists_glued_residue_data (a :: a' :: w) (G (b r))) ?_ r)).mp
          (height_growth_sum_mul (eight_mul_sq_le_add_three_cube ν (transfer_mem_product_iff.2 (v1.trans_le hm)) r) (fun s => mixed_anticommutator_eq_scaled_delta (b' s)) (by simp; omega))
        rw [sub_mulVec, smul_mulVec, one_mulVec]
        funext s
        rw [h7, v2]
        rfl
    rw [← sub_add_cancel (R.exists_glued_residue_data (a :: w) (G t)) (∑ r, J t r * R.exists_glued_residue_data (a :: w) (G (b r)))]
    refine (((mixed_anticommutator_eq_scaled_delta t).up (mul_dvd_mul_left _ (pow_dvd_pow D (by omega))) (by positivity)).add (height_growth_sum_mul (e := 1) (fun r =>
      (s2 t r).up (g1.trans (by simp)) (by positivity)) y2 (by simp; omega)) (le_add_self.trans level_subgroup_of_matrix_and_polynomial)).up ⟨D, ?_⟩ (by positivity)
    rw [show 2 * (a :: w).length - 1 = 2 * w.length + 1 from rfl, pow_succ δ]
    generalize δ ^ (2 * w.length) = z
    rw [hδ]
    ring
  refine expression_bound_of_height (D := δ ^ (2 * M) * D) (by positivity) ?_ fun z ⟨t, w, hw, e⟩ => e ▸ (main M le_rfl t w (hw.trans m1.1)).up
    (mul_comm D _ ▸ mul_dvd_mul_left D (pow_dvd_pow δ (by omega))) (by positivity)
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos (hc M m1.2))
  rw [hδ, ← pow_mul, ← pow_succ, pow_mul 2, pow_mul 2, pow_add 2]
  exact Nat.pow_le_pow_left (spe_100.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) _)) _

theorem height_growth_of_glued_residues {ψ : A →ₐ[ℂ] A} {T : transform_compatible N ℂ} (h : R.Sub ψ T) (hT : ∀ a b, HeightGrowthBounds k (D ^ 1) (T a b)) (hD : N ≤ D) (w : List (Fin N)) :
    ∀ f, (∀ u, u.length = w.length → HeightGrowthBounds k E (R.exists_glued_residue_data u f)) → HeightGrowthBounds k (E * D ^ (2 * w.length)) (R.exists_glued_residue_data w (ψ f)) := by
  induction w with
  | nil => exact fun f hf => by simpa [PointedDifferentialAlgebra.exists_glued_residue_data, (h f).1] using hf [] rfl
  | cons a w ih =>
    intro f hf
    simp only [PointedDifferentialAlgebra.exists_glued_residue_data, (h f).2, glued_residue_data_sum, (transform_linear_form_eq R w).map_smul, smul_eq_mul]
    exact (show 1 + 2 * w.length + 1 = 2 * (a :: w).length by simp; omega) ▸ height_growth_sum_mul (fun b => hT b a)
      (fun b => ih _ fun u c => hf (b :: u) (congrArg (· + 1) c)) ((Fintype.card_fin N).trans_le hD)
theorem det_evaluation_bound {φ : Fin (N + 1) → A} (h : ∀ i, DifferentialHeightData k R 1 (m + 1) (D ^ e) (φ i)) (h1 : (N + 1).factorial ≤ D) (h2 : 2 ^ m ∣ D) :
    DifferentialHeightData k R 1 m (D ^ ((e + 1) * (N + 1) + 1)) (R.wei_130 φ).det :=
  determinant_bound_of_sum_mul (Φ := fun e => DifferentialHeightData k R 1 m (D ^ e)) differential_height_of_entry_bound (fun h h' => h.mul h' ((Nat.factorial_pos _).trans_le h1) one_pos h2) DifferentialHeightData.exi_106
    (fun h => differential_height_block_diagonal (fun σ _ => h σ) (card_perm_le_of_factorial_le h1)) fun i => Fin.cases (fun w hw => h i w (hw.trans m.le_succ)) fun p =>
      fixed_or_fixed_iff_ad_eigenvalue.2 fun w hw => fixed_or_fixed_iff_ad_eigenvalue.1 (h i) (p :: w) (Nat.succ_le_succ hw)
theorem algebra_compatibility_2 : coefficient_valuation_condition := fun k N j => by
  obtain ⟨c, hc⟩ : Int_100 fun X => (2 * X + X + (N + 1).factorial) * (1 + (((((1 + 1) * N + 1) * j + (1 + 2 * X) + 1) * (N + 1) + 1) +
    ((1 + 1) * (N + 1) + 1 + 1) * (j - 1) + 1)) := by pb
  refine ⟨c, fun A _ _ R κ ι φ ψ T z M H h1 h2 => ?_⟩
  have m1 : M + 1 ≤ M + H + 2 ∧ H ≤ M + H + 2 ∧ 2 ≤ M + H + 2 := by omega
  generalize M + H + 2 = X at m1
  obtain ⟨D, d1, d2, d3, analytic_complexity_bound⟩ : ∃ D, (N + 1).factorial ≤ D ∧ 2 ^ M ∣ D ∧ D ≤ 2 ^ (2 * X + X + (N + 1).factorial) ∧
      ∀ a ∈ R.exists_nonsingular_derivative_matrix φ (M + 1) ∪ {x | x = z ∨ ∃ g a b, x = T g a b}, HeightGrowthBounds k (D ^ 1) a := by
    obtain ⟨D, a1, a2, a3⟩ := exists_common_height_bound h2
    refine ⟨D * 2 ^ M * (N + 1).factorial, Nat.le_mul_of_pos_left _ (by positivity), (dvd_mul_left _ _).mul_right _, ?_,
      fun a ha => (a3 a ha).up ⟨_, by rw [pow_one, mul_assoc]⟩ (by positivity)⟩
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (a2.trans (Nat.pow_le_pow_right two_pos (by omega)))
      (Nat.pow_le_pow_right two_pos (by omega))) Nat.lt_two_pow_self.le
  have d0 := (Nat.factorial_pos _).trans_le d1
  have tez_100 : ∀ i, DifferentialHeightData k R 1 (M + 1) (D ^ 1) (φ i) := fun i => fixed_or_fixed_iff_ad_eigenvalue.2 fun w hw => analytic_complexity_bound _ (.inl ⟨i, w, hw, rfl⟩)
  have twm_100 : ∀ g a b, HeightGrowthBounds k (D ^ 1) (T g a b) := fun g a b => analytic_complexity_bound _ (.inr (.inr ⟨g, a, b, rfl⟩))
  have analytic_tensor_entry : ∀ g i, DifferentialHeightData k R 1 (M + 1) (D ^ (((1 + 1) * N + 1) * j + (1 + 2 * X))) ((T g).det ^ j • ψ g (φ i)) := fun g i => by
    rw [pow_add, pow_mul]
    exact (fixed_or_fixed_iff_ad_eigenvalue.2 fun w hw => HeightGrowthBounds.le (pow_add D _ _ ▸ height_growth_of_glued_residues (h1 g) (twm_100 g) (N.le_succ.trans ((Nat.self_le_factorial _).trans d1)) w _
      fun u c => fixed_or_fixed_iff_ad_eigenvalue.1 (tez_100 i) u (c.trans_le hw)) d0 (by omega)).smul ((det_height_growth_bound ((Nat.factorial_le N.le_succ).trans d1) (twm_100 g)).pow j)
  refine expression_bound_of_height (pow_pos d0 _) ((Nat.pow_le_pow_left d3 _).trans ((pow_mul _ _ _).ge.trans
    (Nat.pow_le_pow_right two_pos (hc X m1.2.2)))) ?_
  rintro _ (⟨i, w, hw, rfl⟩ | ⟨p, w, hw, rfl⟩)
  · exact (fixed_or_fixed_iff_ad_eigenvalue.1 (tez_100 i) w (hw.trans M.le_succ)).le d0 le_self_add
  · rw [pow_add]
    refine fixed_or_fixed_iff_ad_eigenvalue.1 (((det_evaluation_bound (fun i => ?_) d1 d2).mul ((det_evaluation_bound (fun i => tez_100 _) d1 d2).pow d0 one_pos d2 _) d0 one_pos d2).smul
      (analytic_complexity_bound z (.inr (.inl rfl)))) w hw
    rw [Function.update_apply]
    split_ifs
    exacts [analytic_tensor_entry _ _, (tez_100 _).le d0 one_pos (by omega)]

end finite_scale_index.weight_submonoid.PolynomialDescent
