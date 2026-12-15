module
public import P.SpecializationComparison_M44924
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.is_intermediate_number_field
open Module
open scoped Matrix

private theorem span_eq_top_of_trivial_annihilator {K ι T : Type} [Field K] [Fintype T] [DecidableEq T] (g : ι → T → K)
    (h : ∀ c : T → K, (∀ i, ∑ t, c t * g i t = 0) → c = 0) :
    Submodule.span K (Set.range g) = ⊤ := by
  by_contra eva_108
  obtain ⟨f, eq_zero_of_rat_mul_integral, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 eva_108)
  have hc : (fun t => f fun k => if t = k then (1 : K) else 0) = 0 := h _ fun i => by
    have h1 : f (g i) = 0 := hf (Submodule.subset_span ⟨i, rfl⟩)
    rw [LinearMap.pi_apply_eq_sum_univ] at h1
    exact (Finset.sum_congr rfl fun t _ => by rw [smul_eq_mul, mul_comm]).trans h1
  apply eq_zero_of_rat_mul_integral
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
  simp [show ∀ t, (f fun k => if t = k then (1 : K) else 0) = 0 from fun t => congrFun hc t]

private theorem exists_nonzero_det_of_trivial_kernel {K ι T : Type} [Field K] [Fintype T] [DecidableEq T]
    (g : ι → T → K) (h : ∀ c : T → K, (∀ i, ∑ t, c t * g i t = 0) → c = 0) :
    ∃ I : T → ι, (Matrix.of fun t => g (I t)).det ≠ 0 := by
  obtain ⟨b, hbw, hlo_136, hli⟩ := exists_linearIndependent K (Set.range g)
  have commuting_matrix_polynomial_relation : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → T → K)) := by
    rw [Subtype.range_coe, hlo_136, span_eq_top_of_trivial_annihilator g h]
  let e : b ≃ T := (Basis.mk hli commuting_matrix_polynomial_relation).indexEquiv (Pi.basisFun K T)
  have hmem : ∀ t : T, ∃ j, g j = (e.symm t : T → K) := fun t => hbw (e.symm t).2
  refine ⟨fun t => (hmem t).choose, ?_⟩
  have height_bihomogeneous_le : (Matrix.of fun t => g ((hmem t).choose)).row = fun t => (e.symm t : T → K) :=
    funext fun t => (hmem t).choose_spec
  have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp (by
    rw [height_bihomogeneous_le]; exact hli.comp _ e.symm.injective)
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit).ne_zero

theorem derivation_expansion_in_dual_basis {E K T : Type} [Field E] [Field K] [Algebra E K] [Fintype T] [DecidableEq T]
    (ξ : T → K) (D : T → Derivation E K K) (h_loc_16134 : ∀ t t', D t (ξ t') = if t = t' then 1 else 0)
    (dif_105 : ∀ D' : Derivation E K K, (∀ t, D' (ξ t) = 0) → D' = 0)
    {p m : ℕ} (V : Fin p → Fin m → K) (z : Fin m → K)
    (hinj : ∀ D' : Derivation E K K, (∀ i, ∑ l, V i l * D' (z l) = 0) → D' = 0)
    (h_loc_21743 : ∀ D' : Derivation E K K, (∀ u : Derivation E K K, ∃ s : Derivation E K K,
      ∀ i, D' (∑ l, V i l * u (z l)) = ∑ l, V i l * s (z l)) → D' = 0) :
    ∃ J : Option T → T → Fin p,
      (Matrix.of fun t t' => ∑ l, V (J none t) l * D t' (z l)).det ≠ 0 ∧
      (Matrix.of fun s t : T => D t ((Matrix.of fun a b => ∑ l, V (J (some s) a) l * D b (z l)).det /
        (Matrix.of fun a b => ∑ l, V (J none a) l * D b (z l)).det)).det ≠ 0 := by
  classical
  let W : Fin p → Derivation E K K →ₗ[K] K := fun i =>
    { toFun := fun D' => ∑ l, V i l * D' (z l)
      map_add' := fun D' D'' => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c D' => by simp [Finset.mul_sum, mul_left_comm] }
  have hW : ∀ i D', W i D' = ∑ l, V i l * D' (z l) := fun _ _ => rfl
  have happ : ∀ (c : T → K) x, (∑ t, c t • D t) x = ∑ t, c t * D t x := by
    intro c x
    have := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := E) (A := K) (M := K))
      (fun t => c t • D t) Finset.univ) x
    simpa [Derivation.coeFnAddMonoidHom_apply] using this
  have h_loc_13235 : ∀ i (c : T → K), W i (∑ t, c t • D t) = ∑ t, c t * W i (D t) := by
    intro i c
    simp only [map_sum, map_smul, smul_eq_mul]
  have hli : ∀ c : T → K, ∑ t, c t • D t = 0 → c = 0 := by
    intro c hc
    funext t
    have := congrArg (fun d : Derivation E K K => d (ξ t)) hc
    simpa [happ, h_loc_16134, Finset.sum_ite_eq'] using this
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ u : Derivation E K K, u = ∑ t, u (ξ t) • D t := by
    intro u
    refine (sub_eq_zero.1 (dif_105 _ fun t => ?_))
    simp [happ, h_loc_16134, Finset.sum_ite_eq']
  let w : Fin p → T → K := fun i t => W i (D t)
  obtain ⟨J₀, hJ₀⟩ := exists_nonzero_det_of_trivial_kernel w fun c hc =>
    hli c (hinj _ fun i => by rw [← hW, h_loc_13235]; exact hc i)
  let M₀ : Matrix T T K := Matrix.of fun t => w (J₀ t)
  have h_loc_3537 : M₀.det ≠ 0 := hJ₀
  let c : Fin p → T → K := fun a q => (M₀.updateRow q (w a)).det / M₀.det
  have h_loc_16502 : ∀ a t, w a t = ∑ q, c a q * M₀ q t := by
    intro a t
    have h := congrFun (Matrix.mulVec_cramer M₀ᵀ (w a)) t
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.det_transpose, Pi.smul_apply,
      smul_eq_mul, Matrix.cramer_transpose_apply] at h
    have hsum : ∑ q, c a q * M₀ q t = (∑ q, M₀ q t * (M₀.updateRow q (w a)).det) / M₀.det := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun q _ => by simp only [c]; ring
    rw [hsum, h]
    field_simp
  have h_loc_7916 : ∀ a (X : Derivation E K K), W a X = ∑ q, c a q * W (J₀ q) X := by
    intro a X
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad X]
    simp only [h_loc_13235, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show W a (D t) = w a t from rfl, h_loc_16502 a t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [M₀, w, Matrix.of_apply]
    ring
  have h_loc_5765 : ∀ D' : Derivation E K K, (∀ a q, D' (c a q) = 0) → D' = 0 := by
    intro D' hD'
    refine h_loc_21743 D' fun u => ?_
    obtain ⟨y, hy⟩ : ∃ y : T → K, M₀ *ᵥ y = fun q => D' (W (J₀ q) u) :=
      ⟨M₀⁻¹ *ᵥ fun q => D' (W (J₀ q) u), by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h_loc_3537), Matrix.one_mulVec]⟩
    refine ⟨∑ t, y t • D t, fun i => ?_⟩
    rw [← hW, ← hW, h_loc_7916 i u, h_loc_7916 i, map_sum D']
    refine Finset.sum_congr rfl fun q _ => ?_
    have polynomial_descent_of_dehomogenization : D' (W (J₀ q) u) = (M₀ *ᵥ y) q := (congrFun hy q).symm
    rw [Derivation.leibniz, hD', smul_zero, add_zero, smul_eq_mul, h_loc_13235, polynomial_descent_of_dehomogenization]
    simp only [Matrix.mulVec, dotProduct, M₀, w, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  obtain ⟨I, hI⟩ := exists_nonzero_det_of_trivial_kernel (fun matrix_relation_of_mem : Fin p × T => fun t => D t (c matrix_relation_of_mem.1 matrix_relation_of_mem.2))
    fun x hx => hli x (h_loc_5765 _ fun a q => by rw [happ]; exact hx (a, q))
  have h_loc_12675 : ∀ a q, M₀.updateRow q (w a) = Matrix.of fun t => w (Function.update J₀ q a t) := by
    intro a q
    ext t t'
    by_cases h : t = q
    · subst h
      simp [Matrix.updateRow_apply]
    · simp [Matrix.updateRow_apply, h, M₀]
  refine ⟨fun o => o.elim J₀ fun s => Function.update J₀ (I s).2 (I s).1, hJ₀, ?_⟩
  have h_loc_21243 : (Matrix.of fun s t : T =>
      D t ((Matrix.of fun a b => ∑ l, V (Function.update J₀ (I s).2 (I s).1 a) l * D b (z l)).det /
        (Matrix.of fun a b => ∑ l, V (J₀ a) l * D b (z l)).det)) =
      Matrix.of fun s t => D t (c (I s).1 (I s).2) := by
    ext s t
    show _ = D t ((M₀.updateRow (I s).2 (w (I s).1)).det / M₀.det)
    rw [h_loc_12675]
    rfl
  show (Matrix.of fun s t : T =>
      D t ((Matrix.of fun a b => ∑ l, V (Function.update J₀ (I s).2 (I s).1 a) l * D b (z l)).det /
        (Matrix.of fun a b => ∑ l, V (J₀ a) l * D b (z l)).det)).det ≠ 0
  rw [h_loc_21243]
  exact hI

end Corollaries_1.LogCotangent_1.is_intermediate_number_field
