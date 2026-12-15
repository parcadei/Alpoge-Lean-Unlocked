import Mathlib
import P.EquivariantDomainMap_M96860
import P.IsolateWeightComponent_M46480
import P.ExistsBaseCoordinatesOfGaloisStableLin_M81385
import P.ExistsBoundedEliminantOfInvariantFamil_M84557
import P.ExistsResidueSpecialization_M20525
import P.AevalMulVecOfEigenvector_M69123

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.has_prescribed_valuation_exponents
open Matrix Polynomial

section h_arg_4872
variable {n : ℕ}

theorem aeval_mul_vec_of_eigenvector_1 {M : transform_compatible n ℂ} {w : Fin n → ℂ} {μ : ℂ} (h : M *ᵥ w = μ • w) (P : ℂ[X]) :
    aeval M P *ᵥ w = aeval μ P • w := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [Matrix.add_mulVec, hp, hq, add_smul]
  | monomial k c =>
    have hk : M ^ k *ᵥ w = μ ^ k • w := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, pow_succ', mul_smul]
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, hk, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_assoc]

theorem ad_mul_vec_weight_add (L : IntegralLieBracket n) {z u v : Fin n → ℂ} {l m : ℂ} (hu : ad L ℂ z *ᵥ u = l • u)
    (wed_100 : ad L ℂ z *ᵥ v = m • v) : ad L ℂ z *ᵥ (ad L ℂ u *ᵥ v) = (l + m) • (ad L ℂ u *ᵥ v) := by
  rw [finite_scale_index.L.exists_section_derivative_matrix, hu, wed_100, finite_scale_index.L.ad_smul_of_comm_ring, Matrix.smul_mulVec, Matrix.mulVec_smul, add_smul]

theorem automorphism_mul_vec_rat (σ : ℂ ≃+* ℂ) (M : transform_compatible n ℚ) (z : Fin n → ℂ) :
    σ ∘ (M.map (algebraMap ℚ ℂ) *ᵥ z) = M.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ z) := by
  funext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem eigenvalue_mem_of_mul_vec (M : transform_compatible n ℚ) {μ : ℂ} {z : Fin n → ℂ} (hz : z ≠ 0) (h : M.map (algebraMap ℚ ℂ) *ᵥ z = μ • z) :
    μ ∈ definable_coordinate_bounds M := by
  have m0 := minpoly.ne_zero (rational_matrix_is_integral M)
  have e1 := aeval_mul_vec_of_eigenvector_3 h (minpoly ℚ M)
  rw [← map_aeval_rat_matrix, minpoly.aeval, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec] at e1
  exact mem_rootSet.2 ⟨m0, by by_contra eva_108; exact hz ((smul_eq_zero.1 e1.symm).resolve_left eva_108)⟩

theorem exists_complex_eigenvector_1 (M : transform_compatible n ℚ) {μ : ℂ} (hμ : μ ∈ definable_coordinate_bounds M) : ∃ z : Fin n → ℂ, z ≠ 0 ∧ M.map (algebraMap ℚ ℂ) *ᵥ z = μ • z := by
  have hb' := (mem_rootSet.1 hμ).2
  have hch : eval μ ((M.map (algebraMap ℚ ℂ)).charpoly) = 0 := by
    rw [Matrix.charpoly_map, eval_map_algebraMap]
    obtain ⟨g, hg⟩ := Matrix.minpoly_dvd_charpoly M
    rw [hg, map_mul, hb', zero_mul]
  rw [Matrix.eval_charpoly] at hch
  obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hch
  refine ⟨v, height_cons_one_le_sum, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at wed_100
  rw [← wed_100]; ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem eigenvalue_eq_of_repr_ne_zero {I : Type} [Fintype I] (B : Module.Basis I ℂ (Fin n → ℂ)) {M : transform_compatible n ℂ} {lam : I → ℂ}
    (hB : ∀ j, M *ᵥ B j = lam j • B j) {μ : ℂ} {z : Fin n → ℂ} (hz : M *ᵥ z = μ • z) :
    ∀ j, B.repr z j ≠ 0 → lam j = μ := by
  have h1 : M *ᵥ z = ∑ k, (B.repr z k * lam k) • B k := by
    conv_lhs => rw [← B.sum_repr z]
    rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hB, smul_smul]
  have h2 : μ • z = ∑ k, (B.repr z k * μ) • B k := by
    conv_lhs => rw [← B.sum_repr z]
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_comm]
  have h3 : ∑ k, (B.repr z k * (lam k - μ)) • B k = 0 := by
    simp only [mul_sub, sub_smul, Finset.sum_sub_distrib]
    rw [← h1, ← h2, hz, sub_self]
  intro j hj
  have := Fintype.linearIndependent_iff.1 B.linearIndependent _ h3 j
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hj)

theorem eigenvector_of_simple_eigenvalue {I : Type} [Fintype I] (B : Module.Basis I ℂ (Fin n → ℂ)) {M : transform_compatible n ℂ} {lam : I → ℂ}
    (hB : ∀ j, M *ᵥ B j = lam j • B j) {j : I} (hj : ∀ k, lam k = lam j → k = j) {z : Fin n → ℂ}
    (hz : M *ᵥ z = lam j • z) : z = B.repr z j • B j := by
  have hc := eigenvalue_eq_of_repr_ne_zero B hB hz
  conv_lhs => rw [← B.sum_repr z]
  rw [Finset.sum_eq_single j]
  · intro k _ hk
    by_cases h : B.repr z k = 0
    · rw [h, zero_smul]
    · exact absurd (hj k (hc k h)) hk
  · simp

theorem aeval_mul_vec_of_mem_kernel {A : transform_compatible n ℚ} {P : ℚ[X]} (tan_101 : aeval (0 : ℚ) P = 1) {R : Type} [Field R] [Algebra ℚ R]
    {w : Fin n → R} (hw : A.map (algebraMap ℚ R) *ᵥ w = 0) : (aeval A P).map (algebraMap ℚ R) *ᵥ w = w := by
  rw [map_aeval_rat_matrix, aeval_mul_vec_of_eigenvector_3 (μ := (0 : R)) (by rw [hw, zero_smul]) P, ← map_zero (algebraMap ℚ R),
    aeval_algebraMap_apply, tan_101, map_one, one_smul]

theorem matrix_ext_of_mul_vec_basis {I : Type} [Fintype I] (B : Module.Basis I ℂ (Fin n → ℂ)) {M N : transform_compatible n ℂ}
    (h : ∀ j, M *ᵥ B j = N *ᵥ B j) : M = N :=
  Matrix.toLin'.injective (B.ext fun j => by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h])

end h_arg_4872

theorem polynomial_differential_condition_7 : integer_polynomial_root_and_separation_bounds := by
  classical
  intro D 𝔱 x hmax
  obtain ⟨⟨hx, hsub, hxr⟩, center_eq_comap_1⟩ := hmax
  by_cases hn : D.n = 0
  · haveI : IsEmpty (Fin D.n) := by rw [hn]; exact Fin.isEmpty'
    have sum_mul_map_sub_sum : ∀ (R : Type) (u v : Fin D.n → R), u = v := fun _ u v => funext fun i => isEmptyElim i
    have cont_diff_at_smul_fderiv_apply : ∀ (R : Type) (u v : transform_compatible D.n R), u = v := fun _ u v => Matrix.ext fun i => isEmptyElim i
    refine ⟨1, ⟨⟨⟨fun a => cont_diff_at_smul_fderiv_apply _ _ _, fun y hy => by rwa [sum_mul_map_sub_sum ℝ (_ *ᵥ y) y]⟩, by simp, fun a _ => sum_mul_map_sub_sum _ _ _⟩,
      fun a _ => by rw [sum_mul_map_sub_sum ℚ a 0]; exact 𝔱.zero_mem, ?_, by omega⟩,
      fun δ _ => ⟨0, cont_diff_at_smul_fderiv_apply _ _ _⟩, ⟨0, cont_diff_at_smul_fderiv_apply _ _ _⟩⟩
    exact separable_one.of_dvd (minpoly.dvd ℚ _ (cont_diff_at_smul_fderiv_apply _ _ _))
  have hxp : x ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ hx
  have hab : ∀ t ∈ 𝔱, ∀ u ∈ 𝔱, ad D.L ℚ t *ᵥ u = 0 := fun t ht u hu => (center_eq_comap_1 u).1 hu t ht
  have ty : ∀ t ∈ 𝔱, ad D.L ℝ (cartier_operator_of_perfect_field t) *ᵥ x = 0 := fun t u => finite_scale_index.L.ad_mem_of_mem_derivation_residue (W := ⊥) (fun y v => by
    rw [finite_scale_index.L.real_ad_rat, hab t u y v]; exact funext fun _ => Rat.cast_zero) x hxr
  have sk := fun t u (z : complex_coordinate_condition D.n ℂ) (l : ℂ) =>
    finite_scale_index.LT.ad_kernel_stable (x := z) (l := l) hxp ((finite_scale_index.L.ad_mul_vec_eq_neg_swap _ _).trans (neg_eq_zero.2 (ty t u)))
  simp only [← finite_scale_index.LT.rational_coordinate_eq_block] at sk
  set H₀ : Submodule ℂ (complex_coordinate_condition D.n ℂ) := Submodule.span ℂ (finite_scale_index.LT.rational_to_complex_linear D.n '' (𝔱 : Set (complex_coordinate_condition D.n ℚ))) with h_loc_107
  have hc : ∀ z, z ∈ H₀ ↔ ∀ t ∈ 𝔱, ad D.L ℂ (finite_scale_index.LT.rational_to_complex_linear D.n t) *ᵥ z = 0 := fun z =>
    (finite_scale_index.L.mem_rat_span_iff_forall_linear (R := ℂ)).trans ⟨fun k t u => funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1
      fun φ => congrFun ((finite_scale_index.LT.ad_complexification_1 (L := D.L) t ▸ finite_scale_index.L.linear_map_mul_vec φ _ z :).trans ((center_eq_comap_1 _).1 (k φ) t u)) i,
      fun k φ => (center_eq_comap_1 _).2 fun t u => by
        rw [← finite_scale_index.L.linear_map_mul_vec, ← finite_scale_index.LT.ad_complexification_1, k t u]; exact funext fun _ => φ.map_zero⟩
  have coefficient_linear_map_3 : ∀ z, z ∈ H₀ → ∀ u ∈ H₀, ad D.L ℂ u *ᵥ z = 0 := by
    intro z hz u hu
    have k := (hc z).1 hz
    rw [h_loc_107] at hu
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨t, ht, rfl⟩ := hu; exact k t ht
    | zero => rw [finite_scale_index.L.ad_zero_2, Matrix.zero_mulVec]
    | add u v _ _ hu wed_100 => rw [finite_scale_index.L.ad_add_3, Matrix.add_mulVec, hu, wed_100, add_zero]
    | smul c u _ hu => rw [finite_scale_index.L.ad_smul_of_comm_ring, Matrix.smul_mulVec, hu, smul_zero]
  have h_mem_314 : ∀ u ∈ H₀, ∀ v ∈ H₀, ad D.L ℂ u *ᵥ v = 0 := fun u hu v wed_100 => coefficient_linear_map_3 v wed_100 u hu
  have ha' : ∀ y, (∀ u ∈ H₀, ad D.L ℂ u *ᵥ (ad D.L ℂ u *ᵥ y) = 0) → y ∈ H₀ := fun y k =>
    (hc y).2 fun t u => (sk t u y 0).2 (k _ (Submodule.subset_span ⟨t, u, rfl⟩))
  have hxH : block_mem_lie_algebra_iff x ∈ H₀ := (hc _).2 fun t u => by
    rw [finite_scale_index.LT.rational_coordinate_eq_block, finite_scale_index.L.ad_complexification, ← finite_scale_index.L.complexify_mul_vec_1, ty t u]; exact funext fun _ => Complex.ofReal_zero
  have h_loc_21887 : ∀ v : complex_coordinate_condition D.n ℚ, finite_scale_index.LT.rational_to_complex_linear D.n v = 0 → v = 0 := fun v h => funext fun i => by
    have := congrFun h i; simpa [finite_scale_index.LT.rational_to_complex_linear] using this
  have h_loc_17691 : ∀ δ : transform_compatible D.n ℚ, (∀ t ∈ 𝔱, δ *ᵥ t = t) → ∀ z ∈ H₀, δ.map (algebraMap ℚ ℂ) *ᵥ z = z := by
    intro δ hδ z hz
    rw [h_loc_107] at hz
    induction hz using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨t, ht, rfl⟩ := hu
      calc _ = finite_scale_index.LT.rational_to_complex_linear D.n (δ *ᵥ t) := funext fun i => (RingHom.map_mulVec (algebraMap ℚ ℂ) δ t i).symm
        _ = _ := by rw [hδ t ht]
    | zero => rw [Matrix.mulVec_zero]
    | add u v _ _ hu wed_100 => rw [Matrix.mulVec_add, hu, wed_100]
    | smul c u _ hu => rw [Matrix.mulVec_smul, hu]
  letI := finite_scale_index.LT.mul_mem_both D.L ℂ
  letI := finite_scale_index.LT.la D.L ℂ
  haveI : LieAlgebra.IsKilling ℂ (complex_coordinate_condition D.n ℂ) := finite_scale_index.LT.integral_system_member_spec D.L ℂ hxp
  let H : LieSubalgebra ℂ (complex_coordinate_condition D.n ℂ) :=
    { toSubmodule := H₀
      lie_mem' := fun {u v} hu wed_100 => by
        show ad D.L ℂ u *ᵥ v ∈ H₀
        rw [h_mem_314 u hu v wed_100]; exact H₀.zero_mem }
  haveI : IsLieAbelian H := ⟨fun u v => Subtype.ext (h_mem_314 _ u.2 _ v.2)⟩
  haveI : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => ha' y fun u k =>
    h_mem_314 u k _ ((LieSubalgebra.mem_normalizer_iff' H y).1 m u k)) H.le_normalizer⟩
  haveI : IsAddTorsionFree (complex_coordinate_condition D.n ℂ) := .of_isTorsionFree ℂ _
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (LieAlgebra.Basis ι H) :=
    ⟨_, inferInstance, (LieAlgebra.exists_basis_of_base (LieAlgebra.IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  obtain ⟨I, _, B, w, W⟩ := finite_scale_index.LT.exists_orbit_chart_basis b

  choose α hα using fun k => LinearMap.exists_extend (p := H.toSubmodule) (b.baseSupp k)
  replace hα : ∀ k (h : H), b.baseSupp k h = α k h := fun k h => (LinearMap.congr_fun (hα k) h).symm
  set V : Finset (ι → ℤ) := ((Finset.univ ×ˢ Finset.univ).image (fun p : I × I => w p.1 - w p.2) ∪
    Finset.univ.image w).filter (· ≠ 0) with hV
  let f : (ι → ℤ) → (complex_coordinate_condition D.n ℂ →ₗ[ℂ] ℂ) := fun v => ∑ k, ((v k : ℤ) : ℂ) • α k
  let g : (ι → ℤ) → (𝔱 →ₗ[ℚ] ℂ) := fun v => ((f v).restrictScalars ℚ) ∘ₗ (finite_scale_index.LT.rational_to_complex_linear D.n) ∘ₗ 𝔱.subtype
  have hfv : ∀ v z, f v z = ∑ k, ((v k : ℤ) : ℂ) * α k z := fun v z => by
    simp [f, LinearMap.sum_apply]
  have hg : ∀ v ∈ V, LinearMap.ker (g v) ≠ ⊤ := by
    intro v wed_100 htop
    have height_cons_one_le_sum : v ≠ 0 := (Finset.mem_filter.1 wed_100).2
    obtain ⟨h, hh⟩ := finite_scale_index.LT.exists_prescribed_base_coordinates b (fun k => ((v k : ℤ) : ℂ))
    have h_mem_816 : ∀ z ∈ H₀, f v z = 0 := by
      intro z hz
      rw [h_loc_107] at hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨t, ht, rfl⟩ := hz
        exact LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top : (⟨t, ht⟩ : 𝔱) ∈ LinearMap.ker (g v))
      | zero => exact map_zero _
      | add u v' _ _ hu hv' => rw [map_add, hu, hv', add_zero]
      | smul c u _ hu => rw [map_smul, hu, smul_zero]
    have e1 := h_mem_816 h.1 h.2
    rw [hfv] at e1
    have e2 : ((∑ k, v k * v k : ℤ) : ℂ) = 0 := by
      rw [← e1]; push_cast; refine Finset.sum_congr rfl fun k _ => ?_; rw [← hα, hh]
    have spe_100 : ∑ k, v k * v k = 0 := by exact_mod_cast e2
    apply height_cons_one_le_sum; funext k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (v k))).1 spe_100 k (Finset.mem_univ _)
    simpa using this
  obtain ⟨a', -, ha'⟩ := Set.exists_of_ssubset (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt (K := ℚ) (M := 𝔱)
    (Finset.univ : Finset V) (fun v => LinearMap.ker (g v.1)) (fun v => hg v.1 v.2)
    (by rw [ENat.card_eq_top_of_infinite]; exact ENat.coe_lt_top _))
  have h_loc_6259 : ∀ v ∈ V, f v (finite_scale_index.LT.rational_to_complex_linear D.n a'.1) ≠ 0 := fun v wed_100 h0 =>
    ha' (Set.mem_iUnion₂.2 ⟨⟨v, wed_100⟩, Finset.mem_univ _, (LinearMap.mem_ker.2 h0 : a' ∈ LinearMap.ker (g v))⟩)
  set a : complex_coordinate_condition D.n ℚ := a'.1 with h_arg_1638
  have ha : a ∈ 𝔱 := a'.2
  set hA : H := ⟨finite_scale_index.LT.rational_to_complex_linear D.n a, Submodule.subset_span ⟨a, ha, rfl⟩⟩ with weighted_polynomial_element_1
  set lam : I → ℂ := fun j => ∑ k, ((w j k : ℤ) : ℂ) * b.baseSupp k hA with homogeneous_pred
  have h_loc_20150 : ∀ j, lam j = f (w j) (finite_scale_index.LT.rational_to_complex_linear D.n a) := fun j => by
    rw [hfv]; exact Finset.sum_congr rfl fun k _ => by rw [hα]
  have h_loc_24606 : ∀ j j', w j ≠ w j' → lam j ≠ lam j' := by
    intro j j' eva_108 heq
    have wed_100 : w j - w j' ∈ V := Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, j'), by simp, rfl⟩),
      sub_ne_zero.2 eva_108⟩
    apply h_loc_6259 _ wed_100
    have e : f (w j - w j') (finite_scale_index.LT.rational_to_complex_linear D.n a) = lam j - lam j' := by
      rw [h_loc_20150, h_loc_20150, hfv, hfv, hfv, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.sub_apply, Int.cast_sub, sub_mul]
    rw [e, heq, sub_self]
  have hnz : ∀ j, w j ≠ 0 → lam j ≠ 0 := by
    intro j eva_108 heq
    have wed_100 : w j ∈ V := Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩), eva_108⟩
    exact h_loc_6259 _ wed_100 (by rw [← h_loc_20150]; exact heq)
  have h_loc_4009 : ∀ j, ad D.L ℂ (finite_scale_index.LT.rational_to_complex_linear D.n a) *ᵥ B j = lam j • B j := fun j => W.isolate_weight_component hA j
  have h_loc_13737 : (ad D.L ℚ a).map (algebraMap ℚ ℂ) = ad D.L ℂ (finite_scale_index.LT.rational_to_complex_linear D.n a) := (finite_scale_index.LT.ad_complexification_1 a).symm
  have h_le_214 : ∀ j, (ad D.L ℚ a).map (algebraMap ℚ ℂ) *ᵥ B j = lam j • B j := fun j => by rw [h_loc_13737]; exact h_loc_4009 j
  have hr : ∀ j, lam j ∈ definable_coordinate_bounds (ad D.L ℚ a) := fun j => eigenvalue_mem_of_mul_vec _ (B.ne_zero j) (h_le_214 j)

  set A := ad D.L ℚ a with h_arg_14139
  have integer_exponent_data_extension := minpoly.ne_zero (rational_matrix_is_integral A)
  obtain ⟨P, h_inj_2, hP⟩ := finite_scale_index.fib_100.PolynomialGaloisGroup_1.exists_bounded_eliminant_of_invariant_family (minpoly ℚ A) integer_exponent_data_extension
  set δ₀ := aeval A P with hδ₀
  have h_loc_23814 : δ₀.map (algebraMap ℚ ℂ) = aeval (A.map (algebraMap ℚ ℂ)) P := map_aeval_rat_matrix A P
  have h_loc_22406 : ∀ j, δ₀.map (algebraMap ℚ ℂ) *ᵥ B j = aeval (lam j) P • B j := fun j => by
    rw [h_loc_23814]; exact aeval_mul_vec_of_eigenvector_3 (h_le_214 j) P
  obtain ⟨t₀, ht₀, h_ne_zero_476⟩ : ∃ t ∈ 𝔱, t ≠ 0 := by
    by_contra hcon; push_neg at hcon
    have i0 : Fin D.n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hm : (Pi.single i0 (1 : ℚ) : complex_coordinate_condition D.n ℚ) ∈ 𝔱 := (center_eq_comap_1 _).2 fun t ht => by
      rw [hcon t ht, finite_scale_index.L.ad_zero_2, Matrix.zero_mulVec]
    have := congrFun (hcon _ hm) i0
    simp at this
  have h_loc_15052 : (0 : ℂ) ∈ definable_coordinate_bounds A := by
    refine eigenvalue_mem_of_mul_vec A (z := finite_scale_index.LT.rational_to_complex_linear D.n t₀) (fun h => h_ne_zero_476 (h_loc_21887 _ h)) ?_
    rw [h_loc_13737, ← finite_scale_index.LT.complexify_ad_mul_vec_2, hab a ha t₀ ht₀, map_zero, zero_smul]
  have hP0 : aeval (0 : ℂ) P = 1 := by
    have := (hP 0 h_loc_15052).2 0 h_loc_15052 (by rwa [add_zero])
    rw [add_zero] at this
    exact (mul_eq_left₀ (hP 0 h_loc_15052).1).1 this.symm
  have tan_101 : aeval (0 : ℚ) P = 1 := by
    apply (algebraMap ℚ ℂ).injective
    rw [← aeval_algebraMap_apply, map_zero, hP0, map_one]
  have h_loc_16265 : ∀ u, δ₀ * ad D.L ℚ u = ad D.L ℚ (δ₀ *ᵥ u) * δ₀ := by
    have hF : adjoint_defect D.L (δ₀.map (algebraMap ℚ ℂ)) = 0 := by
      refine B.ext fun j => ?_
      rw [LinearMap.zero_apply]
      refine Matrix.toLin'.injective (B.ext fun j' => ?_)
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec, adjoint_defect_apply, Matrix.sub_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h_loc_22406, h_loc_22406, finite_scale_index.L.ad_smul_of_comm_ring, Matrix.smul_mulVec, Matrix.mulVec_smul,
        smul_smul, sub_eq_zero]
      by_cases h0 : ad D.L ℂ (B j) *ᵥ B j' = 0
      · rw [h0, Matrix.mulVec_zero, smul_zero]
      have hb := ad_mul_vec_weight_add D.L (h_loc_4009 j) (h_loc_4009 j')
      rw [← h_loc_13737] at hb
      rw [h_loc_23814, aeval_mul_vec_of_eigenvector_3 hb, (hP _ (hr j)).2 _ (hr j') (eigenvalue_mem_of_mul_vec A h0 hb)]
    intro u
    have e := congrArg (fun F => F (fun i => algebraMap ℚ ℂ (u i))) hF
    simp only [adjoint_defect_apply, LinearMap.zero_apply, sub_eq_zero] at e
    rw [← map_ad,
      show (δ₀.map (algebraMap ℚ ℂ)) *ᵥ (fun i => algebraMap ℚ ℂ (u i)) =
        fun i => algebraMap ℚ ℂ ((δ₀ *ᵥ u) i) from
        funext fun k => (RingHom.map_mulVec (algebraMap ℚ ℂ) δ₀ u k).symm,
      ← map_ad, ← Matrix.map_mul, ← Matrix.map_mul] at e
    exact Matrix.map_injective (algebraMap ℚ ℂ).injective e
  have dif_105 : δ₀.det ≠ 0 := det_aeval_ne_zero_of_nonvanishing fun b hb => (hP b hb).1
  have hAx : A.map (algebraMap ℚ ℝ) *ᵥ x = 0 := by
    rw [map_ad]
    have : (fun i => algebraMap ℚ ℝ (a i)) = cartier_operator_of_perfect_field a := funext fun i => by simp [cartier_operator_of_perfect_field]
    rw [this]; exact ty a ha
  have hfx : δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := by rw [map_rat_cast_eq_map_algebra_map]; exact aeval_mul_vec_of_mem_kernel tan_101 hAx
  have h_loc_15813 : ∀ t ∈ 𝔱, δ₀ *ᵥ t = t := fun t ht => by
    have := aeval_mul_vec_of_mem_kernel (R := ℚ) (w := t) tan_101 (by simpa using hab a ha t ht)
    simpa using this
  have h_loc_20076 : RankedValueSpace.root_datum_compatible D 𝔱 δ₀ := ⟨(ordered_family_iso_of_fixed_point D hx h_loc_16265 dif_105 hfx).2.2, dif_105, h_loc_15813⟩
  have h_loc_22422 : (minpoly ℚ δ₀).Separable := (field_extension_polynomial D x hx δ₀ h_loc_16265 dif_105 hfx).2.1
  have hwl : ∀ j j', lam j = lam j' → w j = w j' := fun j j' h => by
    by_contra eva_108; exact h_loc_24606 j j' eva_108 h
  have hPl : ∀ j j', aeval (lam j) P = aeval (lam j') P → w j = w j' := fun j j' h => hwl j j' (h_inj_2 (hr j) (hr j') h)
  have h_loc_5041 : ∀ j, aeval (lam j) P ∈ definable_coordinate_bounds δ₀ := fun j => eigenvalue_mem_of_mul_vec δ₀ (B.ne_zero j) (h_loc_22406 j)
  have h_loc_15284 : ∀ v, δ₀ *ᵥ v = v → v ∈ 𝔱 := by
    intro v wed_100
    have hvc : δ₀.map (algebraMap ℚ ℂ) *ᵥ finite_scale_index.LT.rational_to_complex_linear D.n v = (1 : ℂ) • finite_scale_index.LT.rational_to_complex_linear D.n v := by
      rw [one_smul]
      calc _ = finite_scale_index.LT.rational_to_complex_linear D.n (δ₀ *ᵥ v) := funext fun i => (RingHom.map_mulVec (algebraMap ℚ ℂ) δ₀ v i).symm
        _ = _ := by rw [wed_100]
    have co_mul_vec_eq_map_of_real_mul_vec := eigenvalue_eq_of_repr_ne_zero B h_loc_22406 hvc
    have hmem : finite_scale_index.LT.rational_to_complex_linear D.n v ∈ H₀ := by
      rw [← B.sum_repr (finite_scale_index.LT.rational_to_complex_linear D.n v)]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases h : B.repr (finite_scale_index.LT.rational_to_complex_linear D.n v) j = 0
      · rw [h, zero_smul]; exact H₀.zero_mem
      · have e1 : aeval (lam j) P = aeval (0 : ℂ) P := by rw [co_mul_vec_eq_map_of_real_mul_vec j h, hP0]
        have e2 : lam j = 0 := h_inj_2 (hr j) h_loc_15052 e1
        have spe_100 : w j = 0 := by by_contra hw; exact hnz j hw e2
        exact H₀.smul_mem _ (W.tor j spe_100)
    refine (center_eq_comap_1 v).2 fun t ht => h_loc_21887 _ ?_
    rw [finite_scale_index.LT.complexify_ad_mul_vec_2]; exact (hc _).1 hmem t ht
  have h_loc_18314 : D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱 := by
    have hI : Fintype.card I = D.n := by rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]
    have hz := W.card
    have hrk := finite_scale_index.LT.finrank_eq_card_index b
    have hle : Module.finrank ℂ H₀ ≤ Module.finrank ℚ 𝔱 := by
      set e := Module.finBasis ℚ 𝔱
      have commuting_matrix_polynomial_relation : H₀ ≤ Submodule.span ℂ (Set.range fun i => finite_scale_index.LT.rational_to_complex_linear D.n (e i : complex_coordinate_condition D.n ℚ)) := by
        rw [h_loc_107, Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        have ht' : t = ∑ i, e.repr ⟨t, ht⟩ i • (e i : complex_coordinate_condition D.n ℚ) := by
          have := congrArg Subtype.val (e.sum_repr ⟨t, ht⟩)
          simp only [Submodule.coe_sum, Submodule.coe_smul] at this
          exact this.symm
        rw [ht', map_sum]
        exact Submodule.sum_mem _ fun i _ => by
          rw [map_smul]; exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      calc Module.finrank ℂ H₀ ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range fun i => finite_scale_index.LT.rational_to_complex_linear D.n (e i : complex_coordinate_condition D.n ℚ))) :=
            Submodule.finrank_mono commuting_matrix_polynomial_relation
        _ ≤ Fintype.card (Fin (Module.finrank ℚ 𝔱)) := finrank_range_le_card _
        _ = _ := Fintype.card_fin _
    have hH : Module.finrank ℂ H.toSubmodule = Module.finrank ℂ H₀ := rfl
    have h_lt_1329 : 0 < Fintype.card ι := by
      rw [← hrk, hH]
      exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, Submodule.subset_span ⟨t₀, ht₀, rfl⟩⟩,
        fun h => h_ne_zero_476 (h_loc_21887 _ (congrArg Subtype.val h))⟩
    obtain ⟨j₀, degree_budget⟩ : ∃ j, w j = 0 := by
      by_contra hcon; push_neg at hcon
      have : (Finset.univ.filter fun j => w j = 0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun j _ => hcon j
      omega
    set T := Finset.univ.filter fun j => w j ≠ 0 with hT
    have hme_102 : T.card + Fintype.card ι = D.n := by
      rw [← hz, ← hI, add_comm]
      exact Finset.card_filter_add_card_filter_not _
    have hinj : Set.InjOn (fun j => aeval (lam j) P) (insert j₀ T : Finset I) := by
      intro j hj j' hj' h
      have e := hPl j j' h
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, hT, Finset.mem_filter] at hj hj'
      by_cases hw : w j = 0
      · rcases hj with rfl | hj; rcases hj' with rfl | hj'
        · rfl
        · exact absurd (e.symm.trans hw) hj'.2
        · exact absurd hw hj.2
      · exact W.inj j j' e hw
    have hsub : (insert j₀ T).image (fun j => aeval (lam j) P) ⊆ ((minpoly ℚ δ₀).aroots ℂ).toFinset := by
      intro μ hμ
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hμ
      rw [Multiset.mem_toFinset, mem_aroots]
      exact ⟨minpoly.ne_zero (rational_matrix_is_integral δ₀), (mem_rootSet.1 (h_loc_5041 j)).2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_insert_of_notMem (by simp [hT, degree_budget])] at h1
    have h2 : ((minpoly ℚ δ₀).aroots ℂ).toFinset.card ≤ (minpoly ℚ δ₀).natDegree :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le))
    omega

  have h_exists_188 : ∀ δ, RankedValueSpace.root_datum_compatible D 𝔱 δ → ∃ Q : ℚ[X], δ = aeval δ₀ Q := by
    intro δ hδ
    obtain ⟨⟨h_ne_zero_1125, -⟩, -, h_loc_13320⟩ := hδ
    have commute_adjoin_of_commute_pow : δ * A = A * δ := by rw [h_arg_14139, h_ne_zero_1125 a, h_loc_13320 a ha]
    have h_loc_9329 : ∀ z, ad D.L ℂ (finite_scale_index.LT.rational_to_complex_linear D.n a) *ᵥ (δ.map (algebraMap ℚ ℂ) *ᵥ z) =
        δ.map (algebraMap ℚ ℂ) *ᵥ (ad D.L ℂ (finite_scale_index.LT.rational_to_complex_linear D.n a) *ᵥ z) := fun z => by
      rw [← h_loc_13737, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, commute_adjoin_of_commute_pow]
    have hact : ∀ j, ∃ c : ℂ, δ.map (algebraMap ℚ ℂ) *ᵥ B j = c • B j ∧ (w j = 0 → c = 1) := by
      intro j
      by_cases hw : w j = 0
      · exact ⟨1, by rw [one_smul]; exact h_loc_17691 δ h_loc_13320 (B j) (W.tor j hw), fun _ => rfl⟩
      · refine ⟨_, eigenvector_of_simple_eigenvalue B h_loc_4009 (fun k hk => W.inj k j (hwl k j hk) (by rw [hwl k j hk]; exact hw)) ?_,
          fun h => absurd h hw⟩
        rw [h_loc_9329, h_loc_4009, Matrix.mulVec_smul]
    choose c h_loc_13642 hc1 using hact
    let F : ℂ → ℂ := fun μ => if h : ∃ j, aeval (lam j) P = μ then c h.choose else 0
    have hFc : ∀ j, F (aeval (lam j) P) = c j := by
      intro j
      have h : ∃ j', aeval (lam j') P = aeval (lam j) P := ⟨j, rfl⟩
      simp only [F, dif_pos h]
      have hw := hPl _ _ h.choose_spec
      by_cases h0 : w j = 0
      · rw [hc1 _ (hw.trans h0), hc1 _ h0]
      · rw [W.inj _ _ hw (by rwa [hw])]
    have hroots : ∀ μ ∈ definable_coordinate_bounds δ₀, ∃ j, aeval (lam j) P = μ := by
      intro μ hμ
      obtain ⟨z, h_loc_8439, hz⟩ := exists_complex_eigenvector_1 δ₀ hμ
      obtain ⟨j, hj⟩ : ∃ j, B.repr z j ≠ 0 := by
        by_contra hcon; push_neg at hcon; apply h_loc_8439
        rw [← B.sum_repr z]; simp [hcon]
      exact ⟨j, eigenvalue_eq_of_repr_ne_zero B h_loc_22406 hz j hj⟩
    have hequiv : ∀ σ : InvariantTensorStabilizer, ∀ μ ∈ (minpoly ℚ δ₀).rootSet ℂ, σ (F μ) = F (σ μ) := by
      intro σ μ hμ
      obtain ⟨j, rfl⟩ := hroots μ hμ
      have h_ne_zero_707 : A.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ B j) = σ (lam j) • (σ ∘ B j) := by
        rw [← automorphism_mul_vec_rat, h_le_214 j, finite_scale_index.LT.combine_theta_smul]
      have h_le_6533 : σ ∘ B j ≠ 0 := finite_scale_index.LT.theta_data_injective σ (B.ne_zero j)
      obtain ⟨k, hk⟩ : ∃ k, B.repr (σ ∘ B j) k ≠ 0 := by
        by_contra hcon; push_neg at hcon; apply h_le_6533
        rw [← B.sum_repr (σ ∘ B j)]; simp [hcon]
      have hlk : lam k = σ (lam j) := eigenvalue_eq_of_repr_ne_zero B h_le_214 h_ne_zero_707 k hk
      rw [polynomial_intertwine_of_linear, ← hlk, hFc, hFc]
      by_cases hwk : w k = 0
      · have h_le_1974 : lam k = 0 := by simp [homogeneous_pred, hwk]
        have hlj : lam j = 0 := by rw   [h_le_1974] at hlk; exact (map_eq_zero σ).1 hlk.symm
        have h_loc_4901 : w j = 0 := by by_contra hw; exact hnz j hw hlj
        rw [hc1 j h_loc_4901, hc1 k hwk, map_one]
      · have h_loc_17868 := eigenvector_of_simple_eigenvalue B h_le_214 (j := k)
          (fun k' hk' => W.inj k' k (hwl k' k hk') (by rw [hwl k' k hk']; exact hwk)) (z := σ ∘ B j) (by rw [hlk]; exact h_ne_zero_707)
        have e1 : δ.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ B j) = σ (c j) • (σ ∘ B j) := by
          rw [← automorphism_mul_vec_rat, h_loc_13642, finite_scale_index.LT.combine_theta_smul]
        have e2 : δ.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ B j) = c k • (σ ∘ B j) := by
          conv_lhs => rw [h_loc_17868]
          rw [Matrix.mulVec_smul, h_loc_13642, smul_smul, mul_comm, ← smul_smul, ← h_loc_17868]
        exact smul_left_injective ℂ h_le_6533 (e1.symm.trans e2)
    obtain ⟨Q, hQ⟩ := exists_polynomial_on_weight_spaces (minpoly ℚ δ₀) F hequiv
    refine ⟨Q, Matrix.map_injective (algebraMap ℚ ℂ).injective (matrix_ext_of_mul_vec_basis B fun j => ?_)⟩
    show δ.map (algebraMap ℚ ℂ) *ᵥ B j = (aeval δ₀ Q).map (algebraMap ℚ ℂ) *ᵥ B j
    rw [h_loc_13642, map_aeval_rat_matrix, aeval_mul_vec_of_eigenvector_3 (h_loc_22406 j) Q, hQ _ (h_loc_5041 j), hFc]
  have h_loc_22442 : ∀ z, ad D.L ℂ (finite_scale_index.LT.rational_to_complex_linear D.n a) *ᵥ (ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ z) =
      ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ (ad D.L ℂ (finite_scale_index.LT.rational_to_complex_linear D.n a) *ᵥ z) := fun z => by
    rw [finite_scale_index.L.exists_section_derivative_matrix, (hc _).1 hxH a ha, finite_scale_index.L.ad_zero_2, Matrix.zero_mulVec, zero_add]
  have h_exists_21 : ∀ j, ∃ d : ℂ, ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ B j = d • B j ∧ (w j = 0 → d = 0) := by
    intro j
    by_cases hw : w j = 0
    · exact ⟨0, by rw [zero_smul]; exact h_mem_314 _ hxH _ (W.tor j hw), fun _ => rfl⟩
    · exact ⟨_, eigenvector_of_simple_eigenvalue B h_loc_4009 (fun k hk => W.inj k j (hwl k j hk) (by rw [hwl k j hk]; exact hw))
        (by rw [h_loc_22442, h_loc_4009, Matrix.mulVec_smul]), fun h => absurd h hw⟩
  choose d h_loc_15222 has_matrix_derivative_at_ratio using h_exists_21
  let G : ℂ → ℂ := fun μ => if h : ∃ j, aeval (lam j) P = μ then d h.choose else 0
  have h_loc_19712 : ∀ j, G (aeval (lam j) P) = d j := by
    intro j
    have h : ∃ j', aeval (lam j') P = aeval (lam j) P := ⟨j, rfl⟩
    simp only [G, dif_pos h]
    have hw := hPl _ _ h.choose_spec
    by_cases h0 : w j = 0
    · rw [has_matrix_derivative_at_ratio _ (hw.trans h0), has_matrix_derivative_at_ratio _ h0]
    · rw [W.inj _ _ hw (by rwa [hw])]
  set S : Finset ℂ := Finset.univ.image fun j => aeval (lam j) P
  refine ⟨δ₀, ⟨h_loc_20076, h_loc_15284, h_loc_22422, h_loc_18314⟩, h_exists_188, Lagrange.interpolate S id G, ?_⟩
  have hqc : integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ₀ = δ₀.map (algebraMap ℚ ℂ) := by
    ext i j; show (((δ₀ i j : ℚ) : ℝ) : ℂ) = algebraMap ℚ ℂ (δ₀ i j); simp
  rw [hqc]
  refine matrix_ext_of_mul_vec_basis B fun j => ?_
  show ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ B j = _
  have ind_103 := Lagrange.eval_interpolate_at_node (s := S) (v := id) G (Set.injOn_id _)
    (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  simp only [id] at ind_103
  rw [h_loc_15222, aeval_mul_vec_of_eigenvector_1 (h_loc_22406 j), Polynomial.coe_aeval_eq_eval, ind_103, h_loc_19712]

end finite_scale_index.has_prescribed_valuation_exponents
