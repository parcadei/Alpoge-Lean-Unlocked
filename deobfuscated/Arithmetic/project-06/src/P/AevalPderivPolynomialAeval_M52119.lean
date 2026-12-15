module

public import P.BoundedConstant_M24032

@[expose] public section

open Corollaries_1 AbcStatement_1 UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module Filter Topology
open Function.Periodic ModularForm
open scoped MatrixGroups Classical Manifold

namespace PrimeValuations.B
noncomputable section
variable {p A : ℕ} {f : ℍ → ℂ} {τ : ℍ} {O : ValuationSubring ℂ}

def integral_modular_expansion_1 (O : ValuationSubring ℂ) (p A : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ g : SL(2, ℤ), (dist_le_of_rare_residue_error p g.1 = 1 → ∀ τ, f (g • τ) = f τ) ∧
    ∃ β, (∀ e, β e ∈ O) ∧ has_fourier_expansion_2 p A (fun τ => f (g • τ)) β

theorem integral_modular_expansion_1.evaluation_of_pole_order_neg_one (h : integral_modular_expansion_1 O p A f) : MDiff f := by
  obtain ⟨β, -, e⟩ := (h 1).2
  simpa only [one_smul] using e.1

theorem integral_modular_expansion_1.aev_100 (hp : 0 < p) (h : integral_modular_expansion_1 O p A f) (ν : ℕ) : integral_modular_expansion_1 O p (A + ν * p) ((hecke_transform p)^[ν] f) := by
  obtain ⟨c, hc⟩ := exists_integral_fourier_expansion hp
  induction ν with
  | zero => simpa using h
  | succ ν ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul, ← add_assoc]
    intro g
    obtain ⟨a, β, b, e⟩ := ih g
    refine ⟨fun r τ => (congrFun (hecke_transform_comp hp ih.evaluation_of_pole_order_neg_one g) τ).symm.trans (by rw [funext (a r)]), 
      bounded_constant c (A + ν * p) β,
      fun n => sum_mem fun i _ => mul_mem (mul_mem (sub_mem (natCast_mem _ _) (natCast_mem _ _)) (b i))
        (intCast_mem _ _), ?_⟩
    rw [← hecke_transform_comp hp ih.evaluation_of_pole_order_neg_one g]
    exact fourier_expansion_hecke_transform hp hc e

theorem integral_modular_expansion_1.val (hp : 0 < p) (h : integral_modular_expansion_1 O p A f) {a : ℕ} (ha : A ≤ a * p) {s : ℂ} (s1 : s ∈ O)
    (s2 : s * modular_discriminant τ ∈ O) : s ^ a * f τ ∈ O := by
  have : NeZero p := ⟨hp.ne'⟩
  let T := Set.range fun (g : SL(2, ℤ)) (τ : ℍ) => f (g • τ)
  have m : ∀ i : T, ∃ g : SL(2, ℤ), (fun τ => f (g • τ)) = i.1 := fun i => i.2
  choose q hq using m
  have : Finite T := Finite.of_injective (fun i => dist_le_of_rare_residue_error p (q i).1) fun i i' e => Subtype.ext (by
    rw [← hq i, ← hq i']
    funext τ
    have r : dist_le_of_rare_residue_error p (q i * (q i')⁻¹).1 = 1 := by
      refine (H.reduce_prime_pow_mul p (q i).1 (q i')⁻¹.1).trans (((congrArg (· * _) e).trans
        (H.reduce_prime_pow_mul p (q i').1 (q i')⁻¹.1).symm).trans ?_)
      exact (congrArg (fun g : SL(2, ℤ) => dist_le_of_rare_residue_error p g.1) (mul_inv_cancel (q i'))).trans
        (Matrix.map_one _ Int.cast_zero Int.cast_one)
    rw [← (h _).1 r (q i' • τ), mul_smul, inv_smul_smul])
  have := Fintype.ofFinite T
  let t : SL(2, ℤ) → T → T := fun γ i => ⟨fun τ => i.1 (γ • τ), q i * γ, by simp only [← hq i, mul_smul]⟩
  choose β b e using fun i : T => (h (q i)).2
  have S := number_field_condition_holds_2 O ⊤ T Subtype.val p A (fun i n => ⟨β i n, b i n⟩) hp
    (fun γ => ⟨⟨t γ, t γ⁻¹, fun i => Subtype.ext (by simp [t]), fun i => Subtype.ext (by simp [t])⟩,
      fun _ _ => rfl⟩) (fun _ _ => trivial) fun i τ => hq i ▸ (e i).2 τ
  generalize hM : (Finset.univ.val.map fun i : T => i.1 τ) = M
  have mm : f τ ∈ M := hM ▸ Multiset.mem_map.2 ⟨⟨_, 1, rfl⟩, Finset.mem_univ _, by simp⟩
  have k : ∀ k, (M.map (s ^ a • ·)).esymm k ∈ O := fun k => by
    obtain ⟨P, d, -, e⟩ := S k
    rw [← Multiset.pow_smul_esymm, ← hM, e, Polynomial.aeval_eq_sum_range' (n := a * k + 1)
      (Nat.lt_succ_of_le (d.trans (Nat.div_le_of_le_mul (by nlinarith)))), ← pow_mul, smul_eq_mul,
      Finset.mul_sum]
    refine sum_mem fun i hi => ?_
    rw [← pow_sub_mul_pow s (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), Algebra.smul_def, mul_assoc,
      mul_left_comm (s ^ i), ← mul_pow]
    exact mul_mem (pow_mem s1 _) (mul_mem (P.coeff i).2 (pow_mem s2 _))
  have local_congruence_of_intertwining := Polynomial.monic_multisetProd_X_sub_C (M.map (s ^ a • ·))
  obtain ⟨Q, bracket_quadratic_form_le, -, definable_formula_exists_arrays⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap O ℂ)
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
      by_cases l : n ≤ (M.map (s ^ a • ·)).card
      · rw [Multiset.prod_X_sub_C_coeff _ l]
        exact ⟨⟨_, mul_mem (pow_mem (neg_mem (one_mem O)) _) (k _)⟩, rfl⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
          rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; omega)]
        exact ⟨0, rfl⟩) local_congruence_of_intertwining
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O (s ^ a * f τ) from ⟨Q, definable_formula_exists_arrays, by
    rw [← Polynomial.eval_map, bracket_quadratic_form_le]
    exact (Polynomial.mem_roots local_congruence_of_intertwining.ne_zero).1 (by
      rw [Polynomial.roots_multiset_prod_X_sub_C]; exact Multiset.mem_map_of_mem _ mm)⟩)
  exact hy ▸ y.2

theorem fourier_expansion_linear_combination {κ : Type} [Fintype κ] (c : κ → ℂ) {b : κ → ℍ → ℂ} {β : κ → ℕ → ℂ}
    (h : ∀ k, has_fourier_expansion_2 p A (b k) (β k)) :
    has_fourier_expansion_2 p A (fun τ => ∑ k, c k * b k τ) fun e => ∑ k, c k * β k e :=
  ⟨UpperHalfPlane.mdifferentiable_iff.2 (DifferentiableOn.fun_sum fun k _ =>
    (UpperHalfPlane.mdifferentiable_iff.1 (h k).1).const_mul (c k)), fun τ => by
    convert hasSum_sum fun k (_ : k ∈ Finset.univ) => ((h k).2 τ).mul_left (c k) using 1
    · funext n; simp only [Finset.sum_mul, mul_assoc]
    · simp only [Finset.mul_sum, mul_left_comm]⟩

theorem eq_of_same_fourier_expansion {f' : ℍ → ℂ} {β} (h : has_fourier_expansion_2 p A f β) (h' : has_fourier_expansion_2 p A f' β) : f = f' :=
  funext fun τ => mul_left_cancel₀ (pow_ne_zero A (Complex.exp_ne_zero _)) ((h.2 τ).unique (h'.2 τ))

variable [hp : Fact p.Prime]

theorem prime_complex_subring_mem_valuation_subring (O : ValuationSubring ℂ) (x : prime_complex_subring p) : (x : ℂ) ∈ O := by
  refine (Subring.closure_le (t := O.toSubring)).2 ?_ x.2
  rintro _ rfl
  have e : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (p - 1 + 1) = 1 := by
    rw [Nat.sub_add_cancel hp.out.pos, ← AddChar.map_nsmul_eq_pow]; simp
  refine (O.mem_or_inv_mem _).elim id fun h => ?_
  have := pow_mem h (p - 1)
  rwa [inv_pow, ← eq_inv_of_mul_eq_one_right ((pow_succ _ _).symm.trans e)] at this

theorem modular_family_equivariance {κ : Type} [Finite κ] {b : κ → ℍ → ℂ} {β : κ → ℕ → prime_complex_subring p}
    (ex : ∀ k, has_fourier_expansion_2 p A (b k) fun e => β k e)
    (valuation_bound_polynomial_eval : ∀ (g : SL(2, ℤ)) k, ∃ k', ∀ τ, b k (g • τ) = b k' τ) (σ : ℂ ≃+* ℂ)
    (σ' : prime_complex_subring p ≃+* prime_complex_subring p) (hσ : ∀ x : prime_complex_subring p, σ x = σ' x) (u : κ → κ)
    (hu : ∀ k e, σ' (β k e) = β (u k) e) (τ : ℍ) :
    ∃ τ', modular_discriminant τ' = σ (modular_discriminant τ) ∧ ∀ k, σ (b k τ) = b (u k) τ' := by
  have hb : ∀ i j, b i = b j ↔ β i = β j := fun i j => ⟨fun h => funext fun k =>
    Subtype.ext (congrFun ((ex i).plane_interpolation_bound (h ▸ ex j)) k), fun h => eq_of_same_fourier_expansion (ex i) (h ▸ ex j)⟩
  have m : ∀ a : Set.range b, ∃ i, b i = a.1 := fun a => a.2
  choose x hx using m
  let act : MulAction SL(2, ℤ) (Set.range b) :=
    { smul := fun g a => ⟨fun τ => a.1 (g⁻¹ • τ), (valuation_bound_polynomial_eval g⁻¹ (x a)).imp fun i h => funext fun τ => by
        rw [← h, hx]⟩
      one_smul := fun a => Subtype.ext (funext fun τ => congrArg a.1 (by rw [inv_one, one_smul]))
      mul_smul := fun g h a => Subtype.ext (funext fun τ => congrArg a.1 (by
        rw [_root_.mul_inv_rev, mul_smul])) }
  have hb' : ∀ i j, b (u i) = b (u j) ↔ b i = b j := fun i j => by
    simp only [hb, funext_iff (f := β _), ← hu, EmbeddingLike.apply_eq_iff_eq]
  let l := Equiv.ofBijective (fun a : Set.range b => (⟨_, u (x a), rfl⟩ : Set.range b))
    (Finite.injective_iff_bijective.1 fun a a' h => Subtype.ext (by
      rw [← hx a, ← hx a', ← hb']; exact congrArg Subtype.val h))
  obtain ⟨τ', e⟩ := modular_discriminant_surjective (σ (modular_discriminant τ))
  obtain ⟨g, hg⟩ := fourier_expansion_of_invariance valuation_condition_holds combined_arithmetic_conditions.2.2.2.2.1 Subtype.val
    (fun a : Set.range b => β (x a)) A (fun a => hx a ▸ ex (x a))
    (fun g a τ => congrArg a.1 (inv_smul_smul g τ)) σ'.symm l.symm (fun a k => by
      obtain ⟨a, rfl⟩ := l.surjective a
      rw [l.symm_apply_apply, σ'.symm_apply_eq, hu]
      exact congrFun ((hb _ _).1 (hx (l a))) k) ⊤ (fun _ _ => trivial)
    (σ.symm.toRingHom.comp (Subfield.subtype ⊤)) (fun z hz => σ.symm_apply_eq.2 (by
      rw [hσ, σ'.apply_symm_apply]; rfl)) τ' τ (fun _ => trivial) trivial (σ.eq_symm_apply.2 e.symm)
  refine ⟨g⁻¹ • τ', (modular_discriminant_smul _ _).trans e, fun k => ?_⟩
  have := hg (l ⟨_, k, rfl⟩)
  rw [l.symm_apply_apply] at this
  exact (σ.symm_apply_eq.1 this).symm.trans (congrFun ((hb' _ _).2 (hx ⟨_, k, rfl⟩)) _)

theorem fourier_family_conjugation {κ : Type} [Finite κ] {b : κ → ℍ → ℂ} {β : κ → ℕ → prime_complex_subring p}
    (ex : ∀ k, has_fourier_expansion_2 p A (b k) fun e => β k e)
    (valuation_bound_polynomial_eval : ∀ (g : SL(2, ℤ)) k, ∃ k', ∀ τ, b k (g • τ) = b k' τ) (σ : ℂ ≃+* ℂ)
    (σ' : prime_complex_subring p ≃+* prime_complex_subring p) (hσ : ∀ x : prime_complex_subring p, σ x = σ' x) (u : κ → κ)
    (hu : ∀ k e, σ' (β k e) = β (u k) e) (τ : ℍ) (μ : ℕ) :
    ∃ τ', modular_discriminant τ' = σ (modular_discriminant τ) ∧ ∀ ν ≤ μ, ∀ k, σ ((hecke_transform p)^[ν] (b k) τ) = (hecke_transform p)^[ν] (b (u k)) τ' := by
  have p0 := hp.out.pos
  obtain ⟨c, hc⟩ := exists_integral_fourier_expansion p0
  have a : ∀ ν, ∃ β : κ → ℕ → prime_complex_subring p, (∀ k, has_fourier_expansion_2 p (A + ν * p) ((hecke_transform p)^[ν] (b k))
      fun e => β k e) ∧ ∀ k e, σ' (β k e) = β (u k) e := by
    intro ν
    induction ν with
    | zero => exact ⟨β, by simpa using ex, hu⟩
    | succ ν ih =>
      obtain ⟨β, ex, hu⟩ := ih
      refine ⟨fun k => bounded_constant c (A + ν * p) (β k), fun k => ?_, fun k e => by
        simp only [bounded_constant, map_sum, map_mul, map_sub, map_natCast, map_intCast, hu]⟩
      rw [Function.iterate_succ_apply', Nat.succ_mul, ← add_assoc]
      convert fourier_expansion_hecke_transform p0 hc (ex k) using 2
      simp only [bounded_constant]
      push_cast
      rfl
  choose γ g1 g2 using a
  obtain ⟨τ', e, h⟩ := modular_family_equivariance (κ := Fin (μ + 1) × κ) (A := A + μ * p) (b := fun z => (hecke_transform p)^[z.1] (b z.2))
    (β := fun z n => if (μ - z.1) * p ≤ n then γ z.1 z.2 (n - (μ - z.1) * p) else 0) (fun z => by
      convert (g1 z.1 z.2).shift ((μ - z.1) * p) using 1
      · rw [add_assoc, ← add_mul, Nat.add_sub_cancel' z.1.is_le]
      · funext n; split_ifs <;> rfl)
    (fun g z => (valuation_bound_polynomial_eval g z.2).elim fun k' h => ⟨(z.1, k'), fun τ =>
      (congrFun (iterate_hecke_comp_action p0 (ex z.2).1 g z.1) τ).symm.trans (by rw [funext h])⟩) σ σ' hσ
    (fun z => (z.1, u z.2)) (fun z e => by split_ifs <;> simp [g2]) τ
  exact ⟨τ', e, fun ν l k => h (⟨ν, by omega⟩, k)⟩

variable {i y N r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p}
  {m : Sub p → Fin r → Fin r → prime_complex_subring p} {R : Sub p → ℍ → ℍ → ℂ} {U : Sub p}

theorem rare_residue_distance_estimate (c : PolynomialListBounds i U) (g h : SL(2, ℤ)) : PolynomialListBounds i (aeval_preserves_congruence (dist_le_of_rare_residue_error p g.1) (dist_le_of_rare_residue_error p h.1) U) :=
  H.polynomial_list_bounds_preserved (by simp [H.det_approx_eq]) (by simp [H.det_approx_eq]) c

theorem regroup_matrix_sum (n0 : 0 < n) {M : Fin r → Fin r → ℂ} {x : Fin r → ℂ} {b : Fin r → ℍ → ℂ}
    (h : ∀ t, n * f t = ∑ k, ∑ k', M k k' * x k * b k' t) :
    f = fun t => ∑ k', ((n : ℂ)⁻¹ * ∑ k, M k k' * x k) * b k' t := by
  funext t
  simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [eq_inv_mul_iff_mul_eq₀ (by exact_mod_cast n0.ne'), h, Finset.sum_comm]
  simp only [mul_assoc]

theorem modular_family_differentiable (C : Core i N A r b β n m R) (c : PolynomialListBounds i U) (τ : ℍ) : MDiff (R U τ) := by
  rw [regroup_matrix_sum C.pos.2 fun t => C.tensor U τ t c]
  exact (fourier_expansion_linear_combination _ C.expansion).1

theorem scaled_family_valuation_condition (C : Core i N A r b β n m R) (c : PolynomialListBounds i U) {a : ℕ} (ha : A ≤ a * p) {s : ℂ} (s1 : s ∈ O)
    (s2 : s * modular_discriminant τ ∈ O) : integral_modular_expansion_1 O p A fun t => s ^ a * R U τ t := by
  let γ : Sub p → ℕ → ℍ → ℂ := fun U e τ => ∑ k', ((n : ℂ)⁻¹ * ∑ k, m U k k' * b k τ) * β k' e
  have e2 : ∀ U τ, PolynomialListBounds i U → has_fourier_expansion_2 p A (R U τ) fun e => γ U e τ := fun U τ c => by
    rw [regroup_matrix_sum C.pos.2 fun t => C.tensor U τ t c]
    exact fourier_expansion_linear_combination _ C.expansion
  have e1 : ∀ U e, γ U e = fun τ => ∑ k, ((n : ℂ)⁻¹ * ∑ k', (m U k k' : ℂ) * β k' e) * b k τ := fun U e => by
    funext τ
    simp only [γ, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm.trans (by congr! 2; ring)
  have lv : ∀ U e, PolynomialListBounds i U → integral_modular_expansion_1 O p A (γ U e) := fun U e c g => by
    refine ⟨fun l τ => by simp only [γ, C.level g _ l], ?_⟩
    have c' := rare_residue_distance_estimate c 1 g
    rw [show (fun τ => γ U e (g • τ)) = γ _ e from funext fun τ => congrFun ((e2 U _ c).plane_interpolation_bound (by
      convert e2 _ τ c' using 1
      funext t
      rw [← C.filtration_transport_of_isometry U 1 g τ t c, one_smul])) e, e1]
    refine ⟨_, fun e' => ?_, fourier_expansion_linear_combination _ C.expansion⟩
    obtain ⟨z, hz⟩ := C.integral _ c' e' e
    convert prime_complex_subring_mem_valuation_subring O z using 1
    have := congrArg Subtype.val hz
    push_cast at this
    simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast C.pos.2.ne'), ← this]
    congr! 2; ring
  intro g
  have c' := rare_residue_distance_estimate c g⁻¹ 1
  refine ⟨fun l t => by rw [regroup_matrix_sum C.pos.2 fun t => C.tensor U τ t c]; simp only [C.level g _ l],
    fun e => s ^ a * γ _ e τ, fun e => (lv _ e c').val hp.out.pos ha s1 s2, ?_⟩
  have := fourier_expansion_linear_combination (κ := Unit) (fun _ => s ^ a) fun _ => e2 _ τ c'
  simp only [Finset.univ_unique, Finset.sum_singleton] at this
  convert this using 3 with t
  rw [← one_smul SL(2, ℤ) τ, ← C.filtration_transport_of_isometry U g⁻¹ 1 τ _ c, inv_smul_smul, one_smul]

theorem leading_derivative_estimate (C : Lift i y N A r b β n m R) (c : PolynomialListBounds i U) (h_le_8046 : 37 ≤ p) {τ₀ : ℍ} (j : upper_half_plane_value_1 τ₀ ≠ 0) {μ : ℕ} {ξ : ℂ}
    (e : (hecke_transform p)^[μ] (R U τ) τ₀ = μ.factorial * ξ) (h_loc_24935 : ξ ≠ 0) (z : ∀ ν < μ, (hecke_transform p)^[ν] (R U τ) τ₀ = 0)
    (σ : ℂ ≃+* ℂ) : log ‖σ ξ‖ ≤
      2 * 10 ^ 35 * (μ + N) * (log⁺ ‖σ (modular_discriminant τ)‖ + log⁺ ‖σ (modular_discriminant τ₀)‖ + log p ^ 3) := by
  obtain ⟨σ', hσ⟩ := exists_extension_prime_complex_subring (p := p) ⊤ (fun _ _ => trivial)
    (σ.toRingHom.comp (Subfield.subtype ⊤))
  have hσ' : ∀ x : prime_complex_subring p, σ x = σ' x := fun x => hσ x.1 x.2
  obtain ⟨u, hu, t⟩ := C.twist σ'
  obtain ⟨U', c', t⟩ := t U c
  obtain ⟨τ', a1, a2⟩ := modular_family_equivariance C.expansion C.modular_reindex σ σ' hσ' u hu τ
  obtain ⟨τ₁, evr_100, blm_100⟩ := fourier_family_conjugation C.expansion C.modular_reindex σ σ' hσ' u hu τ₀ μ
  obtain ⟨g, fd⟩ := ModularGroup.exists_smul_mem_fd τ₁
  have c'' := rare_residue_distance_estimate c' g 1
  have d := modular_family_differentiable C.toCore c'' τ'
  have k : ∀ ν ≤ μ, (hecke_transform p)^[ν] (R (aeval_preserves_congruence (dist_le_of_rare_residue_error p g.1) (dist_le_of_rare_residue_error p (1 : SL(2, ℤ)).1) U') τ') (g • τ₁) =
      σ ((hecke_transform p)^[ν] (R U τ) τ₀) := fun ν l => by
    rw [← congrFun (iterate_hecke_comp_action hp.out.pos d g ν) τ₁, funext fun t => C.filtration_transport_of_isometry U' g 1 τ' t c', one_smul,
      regroup_matrix_sum (f := R U' τ') C.pos.2 (t τ'), regroup_matrix_sum C.pos.2 fun t => C.tensor U τ t c,
      iterate_hecke_sum _ fun k => (C.expansion _).1, iterate_hecke_sum _ fun k => (C.expansion _).1]
    simp only [map_sum, map_mul, map_inv₀, map_natCast, hσ', a2, blm_100 ν l]
  obtain ⟨μ', o, -⟩ := C.order _ τ' (g • τ₁) c''
  have := leading_term_of_first_nonzero_iterate hp.out.pos d fd o (by
      rw [modular_value_invariant, upper_half_plane_value_1, evr_100, ← map_ofNat σ, ← map_sub, ← map_mul]; exact (map_ne_zero σ).2 j)
    (ξ := σ ξ) (by rw [k μ le_rfl, e, map_mul, map_natCast]) ((map_ne_zero σ).2 h_loc_24935)
    (fun ν l => by rw [k ν l.le, z ν l, map_zero]) (K := 10 ^ 30 * N) (l := log⁺ ‖modular_discriminant τ'‖ + log p ^ 3)
    (by positivity) fun t => (C.size _ τ' t c'').trans (le_of_eq (by ring))
  rw [modular_discriminant_smul, a1, evr_100] at this
  have l1 : 1 ≤ log p := by
    rw [le_log_iff_exp_le (by positivity)]
    have : (37 : ℝ) ≤ p := by exact_mod_cast h_le_8046
    linarith [exp_one_lt_d9]
  have exists_square_decomposition_of_quartic := le_self_pow₀ l1 three_ne_zero
  have x1 := posLog_nonneg (x := ‖σ (modular_discriminant τ)‖)
  have deformed_anticommutator := posLog_nonneg (x := ‖σ (modular_discriminant τ₀)‖)
  rw [mul_right_comm, mul_add, mul_comm _ (μ : ℝ)]
  refine this.trans (add_le_add (mul_le_mul_of_nonneg_left (by linarith) μ.cast_nonneg) ?_)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) N.cast_nonneg

end
end PrimeValuations.B
