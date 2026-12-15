import P.AnalyticLocalSection_M94713

set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped Matrix

namespace ProjectiveVarieties_1
namespace local_analytic_sublevel_bound_1

section ParameterIdentities
variable {R : Type} [CommRing R] {c : ℕ} {m : Type} [Fintype m]

theorem det_mul_eq_sum_submatrices (P : Matrix (Fin c) m R) (Q : Matrix m (Fin c) R) :
    (P * Q).det = ∑ f : Fin c → m, (∏ i, P i (f i)) * (Q.submatrix f id).det := by
  have e : ∀ i, (P * Q) i = ∑ k, P i k • Q k := fun i => by
    funext j
    simp [Matrix.mul_apply, Finset.sum_apply]
  have s := (Matrix.detRowAlternating : (Fin c → R) [⋀^Fin c]→ₗ[R] R).toMultilinearMap.map_sum
    (fun i k => P i k • Q k)
  have t : ∀ f : Fin c → m, (Matrix.detRowAlternating : (Fin c → R) [⋀^Fin c]→ₗ[R] R).toMultilinearMap
      (fun i => P i (f i) • Q (f i)) = (∏ i, P i (f i)) * (Q.submatrix f id).det := fun f => by
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  show Matrix.detRowAlternating (fun i => (P * Q) i) = _
  simp_rw [e]
  exact s.trans (Finset.sum_congr rfl fun f _ => t f)

theorem normal_level_iteration_bound (P : Matrix (Fin c) m R) (Q : Matrix m (Fin c) R) (h : (P * Q).det ≠ 0) :
    ∃ f : Fin c → m, (Q.submatrix f id).det ≠ 0 := by
  rw [det_mul_eq_sum_submatrices] at h
  by_contra hc
  simp only [not_exists, not_not] at hc
  exact h (Finset.sum_eq_zero fun f _ => by rw [hc f, mul_zero])

theorem tendsto_matrix_family_estimate (P : Matrix (Fin c) m R) (Q : Matrix m (Fin c) R) (h : (P * Q).det ≠ 0) :
    ∃ f : Fin c → m, (P.submatrix id f).det ≠ 0 := by
  rw [← Matrix.det_transpose, Matrix.transpose_mul] at h
  obtain ⟨f, hf⟩ := normal_level_iteration_bound _ _ h
  exact ⟨f, by rwa [← Matrix.det_transpose, Matrix.transpose_submatrix]⟩

end ParameterIdentities

section elimination_value
variable {N : ℕ} {A : Type} [CommRing A] {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k)

def wei_130 {J : Type} (G : J → is_polynomial_map N A) : Matrix J (Fin N) k := Matrix.of fun j i => eval₂ φ x (pderiv i (G j))

theorem eval_jacobian_minor_1 {J : Type} (G : J → is_polynomial_map N A) {c : ℕ} (ι : Fin c → J) (κ : Fin c → Fin N) :
    eval₂ φ x (row_100 G ι κ) = ((wei_130 φ x G).submatrix ι κ).det := (eval₂Hom φ x).map_det _

theorem polynomial_expression_bound_map_of_monomials {J T : Type} [Fintype T] (F : J → is_polynomial_map N A) (H : T → is_polynomial_map N A) (M : J → T → is_polynomial_map N A)
    (hF : ∀ j, F j = ∑ t, M j t * H t) (hH : ∀ t, eval₂ φ x (H t) = 0) (j : J) (i : Fin N) :
    eval₂ φ x (pderiv i (F j)) = ∑ t, eval₂ φ x (M j t) * eval₂ φ x (pderiv i (H t)) := by
  rw [hF j]
  simp only [map_sum, eval₂_sum, Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, hH, zero_mul, add_zero]

theorem exists_sum_mul_of_mem_gen {J : Type} [Fintype J] {G : J → is_polynomial_map N A} {f : is_polynomial_map N A} (hf : f ∈ gen G) :
    ∃ M : J → is_polynomial_map N A, f = ∑ j, M j * G j := by
  obtain ⟨M, e⟩ := (Submodule.mem_span_range_iff_exists_fun (is_polynomial_map N A)).1 hf
  exact ⟨M, by rw [← e]; simp only [smul_eq_mul]⟩

theorem sum_mul_mem_generated_ideal {T : Type} [Fintype T] (G : T → is_polynomial_map N A) (M : T → is_polynomial_map N A) : ∑ t, M t * G t ∈ gen G :=
  Ideal.sum_mem _ fun t _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, rfl⟩)

theorem mul_mem_of_mul_generators_mem {J : Type} [Fintype J] {G : J → is_polynomial_map N A} {I : Ideal (is_polynomial_map N A)} {h : is_polynomial_map N A} (hh : ∀ j, h * G j ∈ I)
    {f : is_polynomial_map N A} (hf : f ∈ gen G) : h * f ∈ I := by
  obtain ⟨M, rfl⟩ := exists_sum_mul_of_mem_gen hf
  rw [Finset.mul_sum]
  exact I.sum_mem fun j _ => by rw [mul_left_comm]; exact I.mul_mem_left _ (hh j)

theorem transfer {J J' : Type} [Fintype J'] {G : J → is_polynomial_map N A} {G' : J' → is_polynomial_map N A} (e : gen G = gen G')
    (o : power_series_evaluation_condition (gen G) φ x) {c : ℕ} {ι : Fin c → J} {κ : Fin c → Fin N} (h : eval₂ φ x (row_100 G ι κ) ≠ 0) :
    ∃ ι' : Fin c → J', eval₂ φ x (row_100 G' ι' κ) ≠ 0 := by
  have m : ∀ t, G (ι t) ∈ gen G' := fun t => by rw [← e]; exact Ideal.subset_span ⟨ι t, rfl⟩
  choose M hM using fun t => exists_sum_mul_of_mem_gen (m t)
  have v : ∀ j, eval₂ φ x (G' j) = 0 := fun j => o.2 _ (by rw [e]; exact Ideal.subset_span ⟨j, rfl⟩)
  have q : (wei_130 φ x G).submatrix ι κ = Matrix.of (fun t j => eval₂ φ x (M t j)) * (wei_130 φ x G').submatrix id κ := by
    ext t i
    simp only [Matrix.submatrix_apply, wei_130, Matrix.of_apply, Matrix.mul_apply, id_eq]
    exact polynomial_expression_bound_map_of_monomials φ x (G ∘ ι) G' M hM v t (κ i)
  rw [eval_jacobian_minor_1, q] at h
  obtain ⟨f, hf⟩ := normal_level_iteration_bound _ _ h
  exact ⟨f, by rwa [eval_jacobian_minor_1]⟩

end elimination_value

section One
variable {N : ℕ} {A : Type} [CommRing A]

theorem rank_of_smooth_localization {J J' : Type} [Fintype J'] {G : J → is_polynomial_map N A} {G' : J' → is_polynomial_map N A} (e : gen G = gen G') {c : ℕ}
    (hr : polynomial_map_family_condition c G) : polynomial_map_family_condition c G' := by
  intro k _ φ x o
  rw [← e] at o
  obtain ⟨ι, κ, hx⟩ := hr k φ x o
  obtain ⟨ι', h'⟩ := transfer φ x e o hx
  exact ⟨ι', κ, h'⟩

theorem family_bound_of_gen_eq {J J' : Type} [Fintype J] [Fintype J'] {G : J → is_polynomial_map N A} {G' : J' → is_polynomial_map N A} (e : gen G = gen G')
    {c : ℕ} (hs : polynomial_map_family_bound c G) : polynomial_map_family_bound c G' := by
  intro k _ φ x o
  rw [← e] at o
  obtain ⟨ι, κ, h, hm, hx⟩ := hs k φ x o
  rw [eval₂_mul] at hx
  have hh : eval₂ φ x h ≠ 0 := left_ne_zero_of_mul hx
  obtain ⟨ι', hι'⟩ := transfer φ x e o (right_ne_zero_of_mul hx)
  have h_loc_13291 : ∀ j, eval₂ φ x (G j) = 0 := fun j => o.2 _ (Ideal.subset_span ⟨j, rfl⟩)
  have h_loc_14238 : ∀ j, eval₂ φ x (G' j) = 0 := fun j => o.2 _ (by rw [e]; exact Ideal.subset_span ⟨j, rfl⟩)
  have hG' : ∀ j, h * G' j ∈ gen (G ∘ ι) := fun j => mul_mem_of_mul_generators_mem hm (by rw [e]; exact Ideal.subset_span ⟨j, rfl⟩)
  choose B hB using fun j => exists_sum_mul_of_mem_gen (hG' j)
  let fin_100 : Matrix (Fin c) (Fin c) (is_polynomial_map N A) := Matrix.of fun s t => B (ι' s) t
  have key : ∀ t, fin_100.det * G (ι t) ∈ gen (G' ∘ ι') := by
    intro t
    have h3 : fin_100 *ᵥ (fun u => G (ι u)) = fun s => h * G' (ι' s) := by
      funext s
      simp only [Matrix.mulVec, dotProduct, fin_100, Matrix.of_apply]
      exact (hB (ι' s)).symm
    have h1 : fin_100.adjugate *ᵥ (fin_100 *ᵥ fun u => G (ι u)) = fin_100.det • fun u => G (ι u) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul]
      funext u
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [h3] at h1
    have h4 := congrFun h1 t
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h4
    rw [← h4]
    have := sum_mul_mem_generated_ideal (G' ∘ ι') (fun s => fin_100.adjugate t s * h)
    simpa only [Function.comp_apply, mul_assoc] using this
  refine ⟨ι', κ, fin_100.det * h, fun j => ?_, ?_⟩
  · rw [mul_assoc, hB j, Finset.mul_sum]
    exact Ideal.sum_mem _ fun t _ => by rw [mul_left_comm]; exact Ideal.mul_mem_left _ _ (key t)
  · have dA : eval₂ φ x fin_100.det = (Matrix.of fun s t => eval₂ φ x (B (ι' s) t)).det := (eval₂Hom φ x).map_det fin_100
    have q : eval₂ φ x h • (wei_130 φ x G').submatrix ι' κ =
        Matrix.of (fun s t => eval₂ φ x (B (ι' s) t)) * (wei_130 φ x G).submatrix ι κ := by
      ext s i
      have l := polynomial_expression_bound_map_of_monomials φ x (fun s => h * G' (ι' s)) (G ∘ ι) (fun s t => B (ι' s) t) (fun s => hB (ι' s))
        (fun t => h_loc_13291 (ι t)) s (κ i)
      simp only [Function.comp_apply, Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, h_loc_14238, zero_mul,
        add_zero] at l
      simpa only [Matrix.smul_apply, Matrix.submatrix_apply, wei_130, Matrix.of_apply, Matrix.mul_apply, smul_eq_mul]
        using l
    have d := congrArg Matrix.det q
    rw [Matrix.det_smul, Matrix.det_mul, Fintype.card_fin] at d
    rw [eval_jacobian_minor_1] at hι'
    rw [eval₂_mul, eval₂_mul]
    refine mul_ne_zero (mul_ne_zero ?_ hh) ?_
    · intro z
      rw [dA] at z
      rw [z, zero_mul] at d
      exact mul_ne_zero (pow_ne_zero _ hh) hι' d
    · rwa [eval_jacobian_minor_1]

end One

section PhasedCongruenceEquiv
variable {N : ℕ} {A : Type} [CommRing A] {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k)

theorem eval_aeval_sum_option {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (y : Fin n → R)
    (F : MvPolynomial (Fin n) R) : eval y (SmoothHypersurfaces_1.subst M F) = eval (M *ᵥ y) F := by
  apply MvPolynomial.induction_on F
  · intro a
    simp [SmoothHypersurfaces_1.subst]
  · intro p q hp hq
    simp only [SmoothHypersurfaces_1.subst, map_add] at hp hq ⊢
    rw [hp, hq]
  · intro p i hp
    simp only [SmoothHypersurfaces_1.subst, map_mul, aeval_X] at hp ⊢
    rw [hp]
    simp [Matrix.mulVec, dotProduct]

theorem eval_linear_substitution (exists_subst_hom_preserving_constant : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws) (h : is_polynomial_map N A) (g : GL (Fin N) A) :
    eval₂ φ x (SmoothHypersurfaces_1.subst g.val h) = eval₂ φ ((g.val.map φ) *ᵥ x) h := by
  rw [← eval_map, ((exists_subst_hom_preserving_constant N A h).2.2.2.2.2.1 k φ).1 g.val, eval_aeval_sum_option, eval_map]

theorem value_direct_sum_ge_log_card (exists_subst_hom_preserving_constant : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws) (G : is_polynomial_map N A) (g : GL (Fin N) A) (i : Fin N) :
    eval₂ φ x (pderiv i (SmoothHypersurfaces_1.subst g.val G)) =
      ∑ l, (g.val.map φ) l i * eval₂ φ ((g.val.map φ) *ᵥ x) (pderiv l G) := by
  rw [← eval_map, ← pderiv_map, ((exists_subst_hom_preserving_constant N A G).2.2.2.2.2.1 k φ).1 g.val,
    (exists_subst_hom_preserving_constant N k (map φ G)).2.2.2.2.2.2.2.1 (g.val.map φ) x i]
  simp only [pderiv_map, eval_map]

theorem gen_subst_eq_move (mv : polynomial_analytic_condition_1) {J : Type} (G : J → is_polynomial_map N A) (g : GL (Fin N) A) :
    gen (fun j => SmoothHypersurfaces_1.subst g.val (G j)) = move g (gen G) := (mv N A (gen G) g).2.2.2.2.1 J G

theorem evaluation_move_iff (mv : polynomial_analytic_condition_1) {J : Type} (G : J → is_polynomial_map N A) (g : GL (Fin N) A) :
    power_series_evaluation_condition (gen fun j => SmoothHypersurfaces_1.subst g.val (G j)) φ x ↔ power_series_evaluation_condition (gen G) φ ((g.val.map φ) *ᵥ x) := by
  rw [gen_subst_eq_move mv]
  exact ((mv N A (gen G) g).2.2.2.2.2.2.1 k φ x).1

theorem exists_nonzero_derivation_minor_1 (exists_subst_hom_preserving_constant : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws) {J : Type} {G : J → is_polynomial_map N A} (g : GL (Fin N) A) {c : ℕ} {ι : Fin c → J}
    {κ : Fin c → Fin N} (hx : eval₂ φ ((g.val.map φ) *ᵥ x) (row_100 G ι κ) ≠ 0) :
    ∃ f : Fin c → Fin N, eval₂ φ x (row_100 (fun j => SmoothHypersurfaces_1.subst g.val (G j)) ι f) ≠ 0 := by
  have hg : g.val.map φ * (g⁻¹).val.map φ = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ φ.map_zero φ.map_one]
  have q : (wei_130 φ x fun j => SmoothHypersurfaces_1.subst g.val (G j)).submatrix ι id =
      (wei_130 φ ((g.val.map φ) *ᵥ x) G).submatrix ι id * g.val.map φ := by
    ext t i
    simp only [Matrix.submatrix_apply, wei_130, Matrix.of_apply, Matrix.mul_apply, id_eq, value_direct_sum_ge_log_card φ x exists_subst_hom_preserving_constant]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have r : (wei_130 φ x fun j => SmoothHypersurfaces_1.subst g.val (G j)).submatrix ι id * ((g⁻¹).val.map φ).submatrix id κ =
      (wei_130 φ ((g.val.map φ) *ᵥ x) G).submatrix ι κ := by
    have s : ∀ X : Matrix (Fin c) (Fin N) k,
        X * ((g⁻¹).val.map φ).submatrix id κ = (X * (g⁻¹).val.map φ).submatrix id κ := fun X => by
      ext a b
      rfl
    rw [s, q, Matrix.mul_assoc, hg, Matrix.mul_one]
    rfl
  rw [eval_jacobian_minor_1, ← r] at hx
  obtain ⟨f, hf⟩ := tendsto_matrix_family_estimate _ _ hx
  exact ⟨f, by rwa [eval_jacobian_minor_1]⟩

theorem system_bound_substitution (exists_subst_hom_preserving_constant : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws) (mv : polynomial_analytic_condition_1) {J : Type} {G : J → is_polynomial_map N A} (g : GL (Fin N) A) {c : ℕ}
    (hr : polynomial_map_family_condition c G) : polynomial_map_family_condition c fun j => SmoothHypersurfaces_1.subst g.val (G j) := by
  intro k _ φ x o
  rw [evaluation_move_iff φ x mv] at o
  obtain ⟨ι, κ, hx⟩ := hr k φ _ o
  obtain ⟨f, hf⟩ := exists_nonzero_derivation_minor_1 φ x exists_subst_hom_preserving_constant g hx
  exact ⟨ι, f, hf⟩

theorem family_bound_substitution (exists_subst_hom_preserving_constant : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws) (mv : polynomial_analytic_condition_1) {J : Type} {G : J → is_polynomial_map N A} (g : GL (Fin N) A) {c : ℕ}
    (hs : polynomial_map_family_bound c G) : polynomial_map_family_bound c fun j => SmoothHypersurfaces_1.subst g.val (G j) := by
  intro k _ φ x o
  rw [evaluation_move_iff φ x mv] at o
  obtain ⟨ι, κ, h, hm, hx⟩ := hs k φ _ o
  rw [eval₂_mul] at hx
  obtain ⟨f, hf⟩ := exists_nonzero_derivation_minor_1 φ x exists_subst_hom_preserving_constant g (right_ne_zero_of_mul hx)
  refine ⟨ι, f, SmoothHypersurfaces_1.subst g.val h, fun j => ?_, ?_⟩
  · have e : gen ((fun j => SmoothHypersurfaces_1.subst g.val (G j)) ∘ ι) =
        (gen (G ∘ ι)).map (aeval fun i => ∑ j, C (g.val i j) * X j : is_polynomial_map N A →ₐ[A] is_polynomial_map N A) := by
      unfold gen
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [e]
    have := Ideal.mem_map_of_mem (aeval fun i => ∑ j, C (g.val i j) * X j : is_polynomial_map N A →ₐ[A] is_polynomial_map N A) (hm j)
    rwa [map_mul] at this
  · rw [eval₂_mul, eval_linear_substitution φ x exists_subst_hom_preserving_constant]
    exact mul_ne_zero (left_ne_zero_of_mul hx) hf

end PhasedCongruenceEquiv

end local_analytic_sublevel_bound_1

open local_analytic_sublevel_bound_1 in
theorem ring_bound_of_analytic_conditions : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws → polynomial_system_jacobian_and_base_change → polynomial_analytic_condition_1 → polynomial_bounds_under_linear_change := by
  intro exists_subst_hom_preserving_constant _ mv N c A J J' _ _ _ G G' g e
  have e' : gen (fun j => SmoothHypersurfaces_1.subst g.val (G j)) = gen G' := (gen_subst_eq_move mv G g).trans e.symm
  exact ⟨fun hr => rank_of_smooth_localization e' (system_bound_substitution exists_subst_hom_preserving_constant mv g hr), fun hs => family_bound_of_gen_eq e' (family_bound_substitution exists_subst_hom_preserving_constant mv g hs)⟩

end ProjectiveVarieties_1
