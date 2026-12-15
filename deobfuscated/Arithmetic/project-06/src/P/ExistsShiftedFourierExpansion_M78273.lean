module
public import P.PrimePowerFiberScaling_M78551
public import P.TorsionCoordinateFourierExpansion_M29212
public import P.FourierExpansionOfAutomorphism_M46123

@[expose] public section

namespace Corollaries_1.IterateUpperBound

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section h_arg_7681

variable {p : ℕ}

private theorem fourier_expansion_neg {A : ℕ} {F : ℍ → ℂ} {φ : ℕ → ℂ}
    (h : has_fourier_expansion_2 p A F φ) : has_fourier_expansion_2 p A (-F) (-φ) := by
  refine ⟨h.1.neg, fun τ => ?_⟩
  simpa [neg_mul, mul_neg] using (h.2 τ).neg

private theorem fourier_expansion_const_of_support_zero (r : ℂ) (φ : ℕ → ℂ) (h0 : φ 0 = r)
    (h : ∀ n, n ≠ 0 → φ n = 0) : has_fourier_expansion_2 p 0 (fun _ => r) φ := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  have := hasSum_single (f := fun n => φ n * Function.Periodic.qParam p τ ^ n) 0
    (fun b hb => by simp [h b hb])
  simpa [h0] using this

private theorem fourier_expansion_unique {A : ℕ} {F F' : ℍ → ℂ} {φ : ℕ → ℂ}
    (h : has_fourier_expansion_2 p A F φ) (h' : has_fourier_expansion_2 p A F' φ) : F = F' := by
  funext τ
  exact mul_left_cancel₀ (pow_ne_zero _ (Function.Periodic.qParam_ne_zero _))
    ((h.2 τ).unique (h'.2 τ))

variable [Fact (1 < p)]

private theorem fourier_expansion_shift_coefficients {A : ℕ} {F : ℍ → ℂ} {c : ℕ → prime_complex_subring p}
    (h : has_fourier_expansion_2 p A F fun k => (c k : ℂ)) (B : ℕ) :
    has_fourier_expansion_2 p (A + B) F
      fun k => ((if B ≤ k then c (k - B) else 0 : prime_complex_subring p) : ℂ) := by
  have : NeZero p := ⟨(prime_power_fiber_scaling_of_one_lt p).ne_zero⟩
  have e : (fun k => ((if B ≤ k then c (k - B) else 0 : prime_complex_subring p) : ℂ)) =
      fun n => if B ≤ n then (c (n - B) : ℂ) else 0 := by
    funext k
    split_ifs <;> simp
  rw [e]
  exact h.shift B

variable (σ : prime_complex_subring p ≃+* prime_complex_subring p)

private theorem fourier_shift_map {A : ℕ} {F : ℍ → ℂ} {c : ℕ → prime_complex_subring p}
    (h : has_fourier_expansion_2 p A F fun k => (σ (c k) : ℂ)) (B : ℕ) :
    has_fourier_expansion_2 p (A + B) F fun k => (σ (if B ≤ k then c (k - B) else 0) : ℂ) := by
  have e : (fun k => (σ (if B ≤ k then c (k - B) else 0) : ℂ)) =
      fun k => ((if B ≤ k then σ (c (k - B)) else 0 : prime_complex_subring p) : ℂ) := by
    funext k
    split_ifs <;> simp
  rw [e]
  exact fourier_expansion_shift_coefficients (c := fun k => σ (c k)) h B

private def conjugate_function_pairs : Set ((ℍ → ℂ) × (ℍ → ℂ)) :=
  {x | ∃ (A : ℕ) (c : ℕ → prime_complex_subring p), has_fourier_expansion_2 p A x.1 (fun k => (c k : ℂ)) ∧
    has_fourier_expansion_2 p A x.2 fun k => (σ (c k) : ℂ)}

private theorem exists_shifted_fourier_expansion {A : ℕ} {x : (ℍ → ℂ) × (ℍ → ℂ)} {c : ℕ → prime_complex_subring p}
    (h₁ : has_fourier_expansion_2 p A x.1 fun k => (c k : ℂ))
    (h₂ : has_fourier_expansion_2 p A x.2 fun k => (σ (c k) : ℂ)) (B : ℕ) :
    ∃ c' : ℕ → prime_complex_subring p, has_fourier_expansion_2 p (A + B) x.1 (fun k => (c' k : ℂ)) ∧
      has_fourier_expansion_2 p (A + B) x.2 fun k => (σ (c' k) : ℂ) :=
  ⟨_, fourier_expansion_shift_coefficients h₁ B, fourier_shift_map σ h₂ B⟩

private theorem constant_pair_mem_conjugate_pairs (r : prime_complex_subring p) :
    ((fun _ => (r : ℂ)), (fun _ => (σ r : ℂ))) ∈ conjugate_function_pairs σ := by
  refine ⟨0, fun n => if n = 0 then r else 0, ?_, ?_⟩
  · exact fourier_expansion_const_of_support_zero _ _ (by simp) (fun n hn => by simp [hn])
  · exact fourier_expansion_const_of_support_zero _ _ (by simp) (fun n hn => by simp [hn])

private def paired_modular_function_subring : Subring ((ℍ → ℂ) × (ℍ → ℂ)) where
  carrier := conjugate_function_pairs σ
  mul_mem' := by
    have : NeZero p := ⟨(prime_power_fiber_scaling_of_one_lt p).ne_zero⟩
    rintro x y ⟨A, c, hx₁, hx₂⟩ ⟨B, d, hy₁, hy₂⟩
    refine ⟨A + B, fun n => ∑ i ∈ Finset.range (n + 1), c i * d (n - i), ?_, ?_⟩
    · convert hx₁.mul hy₁ using 1
      funext n
      simp
    · convert hx₂.mul hy₂ using 1
      funext n
      simp
  one_mem' := by
    have := constant_pair_mem_conjugate_pairs σ 1
    simp only [map_one, OneMemClass.coe_one] at this
    exact this
  add_mem' := by
    have : NeZero p := ⟨(prime_power_fiber_scaling_of_one_lt p).ne_zero⟩
    rintro x y ⟨A, c, hx₁, hx₂⟩ ⟨B, d, hy₁, hy₂⟩
    obtain ⟨c', hc₁, hc₂⟩ := exists_shifted_fourier_expansion σ hx₁ hx₂ B
    obtain ⟨d', hd₁, hd₂⟩ := exists_shifted_fourier_expansion σ hy₁ hy₂ A
    rw [Nat.add_comm B A] at hd₁ hd₂
    refine ⟨A + B, c' + d', ?_, ?_⟩
    · convert hc₁.add hd₁ using 1
    · convert hc₂.add hd₂ using 1
      funext n
      simp
  zero_mem' := by
    have := constant_pair_mem_conjugate_pairs σ 0
    simp only [map_zero, ZeroMemClass.coe_zero] at this
    exact this
  neg_mem' := by
    rintro x ⟨A, c, hx₁, hx₂⟩
    refine ⟨A, -c, ?_, ?_⟩
    · convert fourier_expansion_neg hx₁ using 1
    · convert fourier_expansion_neg hx₂ using 1
      funext n
      simp

private theorem snd_eq_of_fst_eq {x y : (ℍ → ℂ) × (ℍ → ℂ)} (hx : x ∈ conjugate_function_pairs σ)
    (hy : y ∈ conjugate_function_pairs σ) (h : x.1 = y.1) : x.2 = y.2 := by
  have : NeZero p := ⟨(prime_power_fiber_scaling_of_one_lt p).ne_zero⟩
  obtain ⟨A, c, hx₁, hx₂⟩ := hx
  obtain ⟨B, d, hy₁, hy₂⟩ := hy
  obtain ⟨c', hc₁, hc₂⟩ := exists_shifted_fourier_expansion σ hx₁ hx₂ B
  obtain ⟨d', hd₁, hd₂⟩ := exists_shifted_fourier_expansion σ hy₁ hy₂ A
  rw [Nat.add_comm B A] at hd₁ hd₂
  rw [h] at hc₁
  have e := hc₁.plane_interpolation_bound hd₁
  have e' : c' = d' := funext fun k => Subtype.ext (by simpa using congrFun e k)
  subst e'
  exact fourier_expansion_unique hc₂ hd₂

end h_arg_7681

private theorem fourier_family_equivariance (h_le_8273 : polynomial_valuation_condition_10) {p : ℕ} [Fact (1 < p)]
    {ι : Type} [Fintype ι] (f : ι → ℍ → ℂ) (β : ι → ℕ → prime_complex_subring p) (M : ℕ)
    (hf : ∀ a, has_fourier_expansion_2 p M (f a) fun k => (β a k : ℂ))
    (σ : prime_complex_subring p ≃+* prime_complex_subring p) (l : ι ≃ ι) (hl : ∀ a k, σ (β a k) = β (l a) k)
    (S : Finset (Equiv.Perm ι)) (H : MvPolynomial (Option ι) (Polynomial (prime_complex_subring p)))
    (hH : ∀ τ : ℍ, ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
        MvPolynomial.C (f (e a) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom (prime_complex_subring p).subtype (modular_discriminant τ)) H)
    (τ : ℍ) :
    ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
        MvPolynomial.C (f (l (e a)) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom (prime_complex_subring p).subtype (modular_discriminant τ))
        (MvPolynomial.map
          (Polynomial.mapRingHom (σ : prime_complex_subring p →+* prime_complex_subring p)) H) := by
  let G := paired_modular_function_subring σ
  let F : ι → G := fun b => ⟨(f b, f (l b)), M, β b, hf b, by simpa only [hl] using hf (l b)⟩
  let Q : MvPolynomial (Option ι) G :=
    ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (F (e a)))
  let ψ₁ : ℍ → G →+* ℂ := fun t => ((Pi.evalRingHom (fun _ : ℍ => ℂ) t).comp
    (RingHom.fst (ℍ → ℂ) (ℍ → ℂ))).comp G.subtype
  let ψ₂ : ℍ → G →+* ℂ := fun t => ((Pi.evalRingHom (fun _ : ℍ => ℂ) t).comp
    (RingHom.snd (ℍ → ℂ) (ℍ → ℂ))).comp G.subtype
  have h₁ : ∀ t, MvPolynomial.map (ψ₁ t) Q = ∏ e ∈ S, (MvPolynomial.X none - ∑ a,
      MvPolynomial.X (some a) * MvPolynomial.C (f (e a) t)) := by
    intro t
    simp [Q, map_prod, MvPolynomial.map_X, MvPolynomial.map_C, ψ₁, F]
  have h₂ : MvPolynomial.map (ψ₂ τ) Q = ∏ e ∈ S, (MvPolynomial.X none - ∑ a,
      MvPolynomial.X (some a) * MvPolynomial.C (f (l (e a)) τ)) := by
    simp [Q, map_prod, MvPolynomial.map_X, MvPolynomial.map_C, ψ₂, F]
  rw [← h₂]
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  have hx : (Q.coeff m : (ℍ → ℂ) × (ℍ → ℂ)).1 =
      fun t => Polynomial.aeval (modular_discriminant t) (H.coeff m) := by
    funext t
    have := congrArg (fun P : MvPolynomial (Option ι) ℂ => P.coeff m) ((h₁ t).trans (hH t))
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at this
    exact this
  obtain ⟨A, c, hc₁, hc₂⟩ := (Q.coeff m).2
  rw [hx] at hc₁
  have hy : ((fun t => Polynomial.aeval (modular_discriminant t) (H.coeff m)),
      fun t => Polynomial.aeval (modular_discriminant t) ((H.coeff m).map
        (σ : prime_complex_subring p →+* prime_complex_subring p))) ∈ conjugate_function_pairs σ :=
    ⟨A, c, hc₁, fourier_expansion_of_automorphism h_le_8273 _ A c hc₁ σ⟩
  have := snd_eq_of_fst_eq σ (Q.coeff m).2 hy hx
  exact congrFun this τ

private theorem fourier_family_permutation (h_le_8273 : polynomial_valuation_condition_10) {p : ℕ} [Fact (1 < p)]
    {ι : Type} [Fintype ι] (f : ι → ℍ → ℂ) (β : ι → ℕ → prime_complex_subring p) (M : ℕ)
    (hf : ∀ a, has_fourier_expansion_2 p M (f a) fun k => (β a k : ℂ))
    (σ : prime_complex_subring p ≃+* prime_complex_subring p) (l : ι ≃ ι) (hl : ∀ a k, σ (β a k) = β (l a) k)
    (E : Subfield ℂ) (hE : ∀ x ∈ prime_complex_subring p, x ∈ E) (s : E →+* ℂ)
    (hs : ∀ x (hx : x ∈ prime_complex_subring p), s ⟨x, hE x hx⟩ = σ ⟨x, hx⟩)
    (τ₀ τ' : ℍ) (wed_100 : ∀ a, f a τ₀ ∈ E) (hj : modular_discriminant τ₀ ∈ E)
    (hj' : modular_discriminant τ' = s ⟨modular_discriminant τ₀, hj⟩)
    (S : Finset (Equiv.Perm ι)) (hS : 1 ∈ S)
    (H : MvPolynomial (Option ι) (Polynomial (prime_complex_subring p)))
    (hH : ∀ τ : ℍ, ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
        MvPolynomial.C (f (e a) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom (prime_complex_subring p).subtype (modular_discriminant τ)) H) :
    ∃ e ∈ S, ∀ a, s ⟨f (e a) τ₀, wed_100 _⟩ = f (l a) τ' := by
  classical
  have hrel := fourier_family_equivariance h_le_8273 f β M hf σ l hl S H hH τ'
  let incl : prime_complex_subring p →+* E :=
    (prime_complex_subring p).subtype.codRestrict E fun x => hE x x.2
  let ε : Polynomial (prime_complex_subring p) →+* E := Polynomial.eval₂RingHom incl ⟨modular_discriminant τ₀, hj⟩
  have hε : E.subtype.comp ε = Polynomial.eval₂RingHom (prime_complex_subring p).subtype (modular_discriminant τ₀) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [ε, incl]
      rfl
    · simp [ε]
  have h_lt_263 : s.comp ε = (Polynomial.eval₂RingHom (prime_complex_subring p).subtype (modular_discriminant τ')).comp
      (Polynomial.mapRingHom (σ : prime_complex_subring p →+* prime_complex_subring p)) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_eval₂RingHom,
        Polynomial.coe_mapRingHom, Polynomial.map_C, RingHom.coe_coe, Polynomial.eval₂_C,
        Subring.subtype_apply]
      change s (Polynomial.eval₂ incl _ (Polynomial.C r)) = _
      rw [Polynomial.eval₂_C]
      exact hs r r.2
    · simpa [ε] using hj'.symm
  let scale_growth_condition : MvPolynomial (Option ι) E := ∏ e ∈ S, (MvPolynomial.X none - ∑ a,
    MvPolynomial.X (some a) * MvPolynomial.C (⟨f (e a) τ₀, wed_100 _⟩ : E))
  have h_ne_zero_828 : scale_growth_condition = MvPolynomial.map ε H := by
    apply MvPolynomial.map_injective E.subtype Subtype.val_injective
    rw [MvPolynomial.map_map, hε, ← hH τ₀]
    simp [scale_growth_condition, map_prod, MvPolynomial.map_X, MvPolynomial.map_C]
  have h_loc_3471 : ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
      MvPolynomial.C (s ⟨f (e a) τ₀, wed_100 _⟩)) = ∏ e ∈ S, (MvPolynomial.X none - ∑ a,
      MvPolynomial.X (some a) * MvPolynomial.C (f (l (e a)) τ')) := by
    rw [hrel, MvPolynomial.map_map, ← h_lt_263, ← MvPolynomial.map_map, ← h_ne_zero_828]
    simp [scale_growth_condition, map_prod, MvPolynomial.map_X, MvPolynomial.map_C]
  let w : Option ι → MvPolynomial ι ℂ := fun o =>
    o.elim (∑ a, MvPolynomial.X a * MvPolynomial.C (f (l a) τ')) MvPolynomial.X
  have hz := congrArg (MvPolynomial.aeval w) h_loc_3471
  have hR : MvPolynomial.aeval w (∏ e ∈ S, (MvPolynomial.X none - ∑ a,
      MvPolynomial.X (some a) * MvPolynomial.C (f (l (e a)) τ'))) = 0 := by
    rw [map_prod]
    refine Finset.prod_eq_zero hS ?_
    simp [w]
  rw [hR, map_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨e, he, h_le_5623⟩ := hz
  refine ⟨e, he, fun a => ?_⟩
  have : f (l a) τ' - s ⟨f (e a) τ₀, wed_100 _⟩ = 0 := by
    simpa [w] using congrArg (MvPolynomial.eval fun b => if b = a then (1 : ℂ) else 0) h_le_5623
  exact (sub_eq_zero.1 this).symm

theorem fourier_expansion_of_invariance (h_loc_8905 : valuation_condition) (h_le_8273 : polynomial_valuation_condition_10) {p : ℕ} [Fact (1 < p)]
    {ι : Type} [Finite ι] [MulAction SL(2, ℤ) ι] (f : ι → ℍ → ℂ) (β : ι → ℕ → prime_complex_subring p)
    (M : ℕ) (hf : ∀ a, has_fourier_expansion_2 p M (f a) fun k => (β a k : ℂ))
    (hinv : ∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ)
    (σ : prime_complex_subring p ≃+* prime_complex_subring p) (l : ι ≃ ι) (hl : ∀ a k, σ (β a k) = β (l a) k)
    (E : Subfield ℂ) (hE : ∀ x ∈ prime_complex_subring p, x ∈ E) (s : E →+* ℂ)
    (hs : ∀ x (hx : x ∈ prime_complex_subring p), s ⟨x, hE x hx⟩ = σ ⟨x, hx⟩)
    (τ₀ τ' : ℍ) (wed_100 : ∀ a, f a τ₀ ∈ E) (hj : modular_discriminant τ₀ ∈ E)
    (hj' : modular_discriminant τ' = s ⟨modular_discriminant τ₀, hj⟩) :
    ∃ g : SL(2, ℤ), ∀ a, s ⟨f (g • a) τ₀, wed_100 _⟩ = f (l a) τ' := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨H, hH⟩ := h_loc_8905 (prime_complex_subring p) ι p M f (prime_power_fiber_scaling_of_one_lt p).pos
    (fun a => ⟨fun k => (β a k : ℂ), fun k => (β a k).2, hf a⟩) hinv
  obtain ⟨e, he, h_loc_7203⟩ := fourier_family_permutation h_le_8273 f β M hf σ l hl E hE s hs τ₀ τ' wed_100 hj hj' _
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, fun a => by simp⟩) H hH
  obtain ⟨g, hg⟩ := (Finset.mem_filter.1 he).2
  refine ⟨g, fun a => ?_⟩
  rw [← h_loc_7203 a, hg a]

end Corollaries_1.IterateUpperBound
