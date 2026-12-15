module
public import P.NonarchimedeanPlaceBound_M37235

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.nonarchimedean_place_bound

open Matrix

private theorem map_rational_mul_vec {S S' : Type} [CommRing S] [CommRing S'] [Algebra ℚ S] [Algebra ℚ S']
    {n : Type} [Fintype n] (f : S →+* S') (M : Matrix n n ℚ) (x : n → S) :
    (fun p => f ((M.map (algebraMap ℚ S) *ᵥ x) p)) = M.map (algebraMap ℚ S') *ᵥ fun p => f (x p) := by
  funext p
  have h : (M.map (algebraMap ℚ S)).map f = M.map (algebraMap ℚ S') := by
    ext a b
    exact RingHom.congr_fun (RingHom.ext_rat (f.comp (algebraMap ℚ S)) (algebraMap ℚ S')) (M a b)
  rw [RingHom.map_mulVec, h]
  rfl

private theorem semilinear_invariant_subspace {E Ω N : Type} [Field E] [CharZero E] [Field Ω] [CharZero Ω] [Fintype N] [DecidableEq N] (σ : E ≃+* E)
    (s : Ω ≃+* Ω) (A : Matrix N N ℚ) (hA : IsUnit A) (V : Submodule Ω (N → Ω))
    (hV : ∀ v ∈ V, ∃ u ∈ V, (fun i => s (v i)) = (A.map (algebraMap ℚ Ω)).mulVec u) (R : Subalgebra ℚ Ω)
    (φ : R →ₐ[ℚ] E) {m : ℕ} (e : Fin m → N → Ω) (h_loc_7525 : Fin m → N) (h_mem_1664 : ∀ t, e t ∈ V)
    (hlo_136 : ∀ v ∈ V, v = ∑ t, v (h_loc_7525 t) • e t)
    (heR : ∀ t i, e t i ∈ R) (h_arg_173 : ∀ t i, s (e t i) ∈ R)
    (h_surj_15 : ∀ t i, φ ⟨s (e t i), h_arg_173 t i⟩ = σ (φ ⟨e t i, heR t i⟩)) (t : Fin m) :
    ∃ c : Fin m → E, (fun i => σ (φ ⟨e t i, heR t i⟩)) =
      A.map (algebraMap ℚ E) *ᵥ ∑ t', c t' • fun i => φ ⟨e t' i, heR t' i⟩ := by
  have h_loc_5046 : (A⁻¹).map (algebraMap ℚ Ω) * A.map (algebraMap ℚ Ω) = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA),
      Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨u, huV, finite_family_of_valuation_bound⟩ := hV (e t) (h_mem_1664 t)
  have hu : u = (A⁻¹).map (algebraMap ℚ Ω) *ᵥ fun i => s (e t i) := by
    rw [finite_family_of_valuation_bound, Matrix.mulVec_mulVec, h_loc_5046, Matrix.one_mulVec]
  set prime_condition_of_exponent_one : N → R := (A⁻¹).map (algebraMap ℚ R) *ᵥ fun q => ⟨s (e t q), h_arg_173 t q⟩
  have nonvanishing_on_closed_ball_of_preconnected : ∀ p, (prime_condition_of_exponent_one p : Ω) = u p := by
    intro p
    rw [hu]
    exact congrFun (map_rational_mul_vec (R.val : R →+* Ω) A⁻¹ fun q => ⟨s (e t q), h_arg_173 t q⟩) p
  set xR : N → R := ∑ t', prime_condition_of_exponent_one (h_loc_7525 t') • fun i => (⟨e t' i, heR t' i⟩ : R) with h_arg_9749
  have hx : (fun p => (R.val : R →+* Ω) (xR p)) = u := by
    rw [hlo_136 u huV]
    funext p
    simp only [h_arg_9749, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [← nonvanishing_on_closed_ball_of_preconnected]; rfl
  have h_loc_7066 : ∀ i, (⟨s (e t i), h_arg_173 t i⟩ : R) = (A.map (algebraMap ℚ R) *ᵥ xR) i := by
    intro i
    apply Subtype.ext
    have h := congrFun (map_rational_mul_vec (R.val : R →+* Ω) A xR) i
    rw [hx, ← finite_family_of_valuation_bound] at h
    exact h.symm
  refine ⟨fun t' => φ (prime_condition_of_exponent_one (h_loc_7525 t')), ?_⟩
  funext i
  rw [← h_surj_15, h_loc_7066 i]
  have h := congrFun (map_rational_mul_vec (φ : R →+* E) A xR) i
  refine h.trans (congrArg (fun w => (A.map (algebraMap ℚ E) *ᵥ w) i) ?_)
  funext p
  simp only [h_arg_9749, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
  rfl

theorem periodic_automorphism_descent {G : ℕ → ℕ} (h_loc_3734 : factorial_iterate_preserves_submodule G) {E Ω N : Type} [Field E] [CharZero E] [IsAlgClosed E]
    [Field Ω] [CharZero Ω] [Fintype N] [DecidableEq N] (σ : E ≃+* E) (hσ : ∀ a, ∃ j : ℕ, j ≠ 0 ∧ (σ ^ j) a = a)
    (s : Ω ≃+* Ω) (A : Matrix N N ℚ) (hA : IsUnit A) (V : Submodule Ω (N → Ω))
    (hV : ∀ v ∈ V, ∃ u ∈ V, (fun i => s (v i)) = (A.map (algebraMap ℚ Ω)).mulVec u) (R : Subalgebra ℚ Ω)
    (φ : R →ₐ[ℚ] E) {m : ℕ} (e : Fin m → N → Ω) (h_loc_7525 : Fin m → N) (h_mem_1664 : ∀ t, e t ∈ V)
    (h_loc_19121 : ∀ t t', e t (h_loc_7525 t') = if t = t' then 1 else 0) (hlo_136 : ∀ v ∈ V, v = ∑ t, v (h_loc_7525 t) • e t)
    (heR : ∀ t i, e t i ∈ R) (h_arg_173 : ∀ t i, s (e t i) ∈ R)
    (h_surj_15 : ∀ t i, φ ⟨s (e t i), h_arg_173 t i⟩ = σ (φ ⟨e t i, heR t i⟩)) (t : Fin m) (i : N) :
    (σ ^ (G (Fintype.card N)).factorial) (φ ⟨e t i, heR t i⟩) = φ ⟨e t i, heR t i⟩ := by
  set f : Fin m → N → E := fun t i => φ ⟨e t i, heR t i⟩ with h_arg_849
  choose c hc using semilinear_invariant_subspace σ s A hA V hV R φ e h_loc_7525 h_mem_1664 hlo_136 heR h_arg_173 h_surj_15
  have hT : ∀ v ∈ Submodule.span E (Set.range f), ∃ u ∈ Submodule.span E (Set.range f),
      (fun p => σ (v p)) = A.map (algebraMap ℚ E) *ᵥ u := by
    intro v wed_100
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp wed_100
    refine ⟨∑ k, σ (a k) • ∑ l, c k l • f l, Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self l))), ?_⟩
    rw [Matrix.mulVec_sum]
    funext p
    simp only [Matrix.mulVec_smul, ← hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, h_arg_849]
  have blo_104 := h_loc_3734 E σ hσ N A hA _ hT (f t) (Submodule.subset_span (Set.mem_range_self t))
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp blo_104
  have h_loc_16515 : ∀ k l, f k (h_loc_7525 l) = if k = l then 1 else 0 := by
    intro k l
    have h : (⟨e k (h_loc_7525 l), heR k (h_loc_7525 l)⟩ : R) = if k = l then 1 else 0 := by
      apply Subtype.ext
      change e k (h_loc_7525 l) = _
      rw [h_loc_19121 k l]
      split_ifs <;> rfl
    simp only [h_arg_849, h]
    split_ifs <;> simp
  have hdl : ∀ l, d l = if t = l then 1 else 0 := by
    intro l
    have h := congrFun hd (h_loc_7525 l)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h_loc_16515, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [h]
    split_ifs <;> simp
  have h := congrFun hd i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hdl, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  exact h.symm

end Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
