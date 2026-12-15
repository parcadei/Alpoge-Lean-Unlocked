import P.LeExpandedBoundOfLevelLe_M09462
import P.ExistsUniformTraceBound_M45529
import P.FiniteRelationWitnesses_M30362

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.weight_submonoid.PolynomialMatrixSpaces
open Matrix MvPolynomial finite_scale_index PolynomialMethods.AckermannBounds_1 Filter
open finite_scale_index.holds_after_finite_extension.AnalyticContinuation_1 (eval_sum_elim_eq_algebra_map_mul)
open finite_scale_index.H.ArithmeticRepresentations (Alg_100 aeval_eq_zero_of_vanishing)
variable {R : ℕ}

theorem scaled_adjoint_coordinates_formula {ι : Type} [Fintype ι] {J : Matrix ι ι ℂ} {u : ι → ℂ} {μ : ℂ} (l : Fintype.card ι ≤ R) (h : ∀ i j, is_dependent_over_set R (J i j))
    (e : J *ᵥ u = μ • u) (z : u ≠ 0) : is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[5] R) μ := by
  classical
  obtain ⟨i₀, z⟩ := Function.ne_iff.1 z
  have l' := (l.trans (translated_subobject_le R)).trans (translated_subobject_le _)
  let w : (ι × ι → Fin (exists_uniform_valuation_bound_of_is_algebraic R + 1)) × ι → ℂ := fun a => u a.2 / u i₀ * transform_germ_unique (exists_uniform_valuation_bound_of_is_algebraic R) (fun p : ι × ι => J p.1 p.2) a.1
  refine NumberFieldGenerationBounds.cont_diff_at_smul_fderiv_apply (B := exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic R))) (v := w) (i₀ := (0, i₀)) (fun ⟨a, i⟩ => ?_) (by simp only [w, transform_germ_zero, div_self z, mul_one])
    (exists_uniform_valuation_bound_of_is_algebraic R).factorial_pos ((is_unit_factorial_of_le_1 _).trans (translated_subobject_le _)) ((Fintype.card_prod _ _).trans_le
      (mat_101 (card_fin_functions_le ((Fintype.card_prod _ _).trans_le (mat_101 l l))) l'))
  convert (AckermannBounds_1.L.pol_100 fun j (_ : j ∈ Finset.univ) => (mem_and_valuation_lt_one_of_specialization (c := fun p : ι × ι => J p.1 p.2) (k := (i, j)) (is_dependent_over_set_mono_1 (h i j) (translated_subobject_le R)) a).cont_diff_at_complex_linear_apply
    (z := u j / u i₀) fun b => AckermannBounds_1.L.exists_valuation_adapted_coordinates (v := w) (b, j)).mono (B' := exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic R))) (by simpa using mat_101 l' le_rfl) using 1
  have : μ * u i = ∑ j, J i j * u j := (congrFun e i).symm
  simp only [w]
  rw [mul_assoc, ← mul_assoc μ, ← mul_div_assoc, this, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem bounded_automorphy_eigenspace {ι : Type} [Fintype ι] {J : Matrix ι ι ℂ} {μ : ℂ} (b : ContainsSpecialLinear_1 R) (l : Fintype.card ι ≤ R) (h : ∀ i j, is_dependent_over_set R (J i j))
    (m : is_dependent_over_set R μ) : bounded_automorphy_condition (A 1 R) fun u : ι → ℂ => J *ᵥ u = μ • u := fun _ u _ u' q k => funext fun i => by
  have r : 2 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  have p : ∀ c j, is_dependent_over_set R c → ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[8] R) (C c * X (j, ()) : MvPolynomial (ι × Unit) ℂ) := fun c j a =>
    zero_free_polydisc_mul_1 (by simpa using l) (zero_free_polydisc_const a) (zero_free_polydisc_variable (by omega) _) r
  have e : ∀ u : ι → ℂ, (J *ᵥ u) i = (μ • u) i ↔ eval (fun j : ι × Unit => u j.1) (∑ j, C (J i j) * X (j, ())) =
      eval (fun j : ι × Unit => u j.1) (C μ * X (i, ())) := fun u => by simp [mulVec, dotProduct]
  exact (e u').2 ((q _ _ (closed_projective_embedding_mono (monomial_sum_bound (R := exists_uniform_valuation_bound_of_is_algebraic^[8] R) (l.trans (le_iterate_bounded_step _ _)) fun j _ => p _ j (h i j)) (special_linear_small_rank (k := 12) b))
    (closed_projective_embedding_mono (p μ i m) (special_linear_small_rank b))).1 ((e u).1 (congrFun k i)))
theorem reindex_mul_vec {N : ℕ} (T : transform_compatible N ℂ) (s : ℂ) (v : Fin N → ℂ) : eval_sum_elim_eq_algebra_map_mul 1 0 T *ᵥ Fin.cons s v = Fin.cons s (T *ᵥ v) := by
  funext i
  cases i using Fin.cases <;> simp [eval_sum_elim_eq_algebra_map_mul, mulVec, dotProduct, Fin.sum_univ_succ]
theorem isolate_weight_component (aeval_tower_eq_eval_map : K.span_of_bounded_automorphy) (R N : ℕ) (J W : transform_compatible (N + 1) ℂ) (T : transform_compatible N ℂ) (b : ContainsSpecialLinear_1 R) (n : N < R) (blo_104 : ∀ i j, is_dependent_over_set R (J i j))
    (h0 : ∀ i, is_dependent_over_set R (W i 0)) (hW : W.det ≠ 0) (e : J * W = W * eval_sum_elim_eq_algebra_map_mul 1 0 T) (top : ⨆ μ, Module.End.eigenspace T.mulVecLin μ = ⊤)
    (h1 : (T - 1).det ≠ 0) : ∃ (P : transform_compatible N ℂ) (Λ : Fin N → ℂ), P.det ≠ 0 ∧ T * P = P * diagonal Λ ∧ (∀ a, is_dependent_over_set (A 30 R) (Λ a)) ∧
      ∀ i j, is_dependent_over_set (A 30 R) ((W * eval_sum_elim_eq_algebra_map_mul 1 0 P) i j) := by
  have weighted_polynomial_degree := mulVec_injective_of_det_ne_zero hW
  have n : Fintype.card (Fin (N + 1)) ≤ R := (Fintype.card_fin _).trans_le n
  have sp : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val :
      {v : Fin N → ℂ // ∃ μ : ℂ, is_dependent_over_set (A 30 R) μ ∧ T *ᵥ v = μ • v ∧ ∀ i, is_dependent_over_set (A 30 R) ((W *ᵥ Fin.cons 0 v) i)} → _)) := by
    refine top.ge.trans (iSup_le fun μ v wed_100 => ?_)
    replace wed_100 : T *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.1 wed_100
    by_cases z : v = 0
    · exact z ▸ zero_mem _
    have m1 : μ ≠ 1 := fun c => z (eq_zero_of_mulVec_eq_zero h1 (by rw [sub_mulVec, wed_100, c, one_smul, one_mulVec, sub_self]))
    have k : J *ᵥ W *ᵥ Fin.cons 0 v = μ • W *ᵥ Fin.cons 0 v := by
      rw [mulVec_mulVec, e, ← mulVec_mulVec, reindex_mul_vec, wed_100, ← mulVec_smul]
      exact congrArg _ (funext (Fin.cases (mul_zero μ).symm fun _ => rfl))
    have al : is_dependent_over_set (A 1 R) μ := is_dependent_over_set_mono_1 (scaled_adjoint_coordinates_formula n blo_104 k fun c => z (funext fun i => congrFun (eq_zero_of_mulVec_eq_zero hW c) i.succ)) (special_linear_small_rank b)
    let π := LinearMap.funLeft ℂ ℂ (Fin.succ (n := N)) ∘ₗ W⁻¹.mulVecLin
    have hπ : ∀ s x, π (W *ᵥ Fin.cons s x) = x := fun s x => by
      show (W⁻¹ *ᵥ W *ᵥ Fin.cons s x) ∘ Fin.succ = x
      rw [mulVec_mulVec, nonsing_inv_mul _ hW.isUnit, one_mulVec]; rfl
    rw [← hπ 0 v]
    have r := le_expanded_bound_of_level_le 1 R
    have r' := r.trans (le_expanded_bound_of_level_le 1 _)
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ ((aeval_tower_eq_eval_map _ _ (Module.End.eigenspace J.mulVecLin μ) (le_trans b r')
      (n.trans r') fun w a w' a' q h => Module.End.mem_eigenspace_iff.2 (bounded_automorphy_eigenspace (le_trans b r) (n.trans r) (fun i j => is_dependent_over_set_mono_1 (blo_104 i j) r) al
        w a w' a' q (Module.End.mem_eigenspace_iff.1 h))).le (Module.End.mem_eigenspace_iff.2 k)))
    rintro u ⟨k', a⟩
    replace k' : J *ᵥ u = μ • u := Module.End.mem_eigenspace_iff.1 k'
    obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det W).2 hW.isUnit) u
    rw [← Fin.cons_self_tail x] at hx
    rw [← hx, mulVec_mulVec, e, ← mulVec_mulVec, reindex_mul_vec, ← mulVec_smul] at k'
    rw [show x 0 = 0 from by_contra fun c => m1 (mul_left_eq_self₀.1 (congrFun (weighted_polynomial_degree k') 0).symm |>.resolve_right c)] at hx
    refine Submodule.subset_span ⟨⟨Fin.tail x, μ, is_dependent_over_set_mono_1 al (valuation_bound_mono_3 (by omega) R), funext fun i => congrFun (weighted_polynomial_degree k') i.succ, fun i => ?_⟩,
      (hπ 0 _).symm.trans (congrArg π hx)⟩
    rw [hx]
    rw [iterate_bound_add, iterate_bound_add] at a
    exact is_dependent_over_set_mono_1 (a (i, ())) (valuation_bound_mono_3 (by omega) R)
  obtain ⟨κ, a, -, s, li⟩ := exists_linearIndependent' ℂ (Subtype.val :
    {v : Fin N → ℂ // ∃ μ : ℂ, is_dependent_over_set (A 30 R) μ ∧ T *ᵥ v = μ • v ∧ ∀ i, is_dependent_over_set (A 30 R) ((W *ᵥ Fin.cons 0 v) i)} → _)
  have ε := ((Module.Basis.mk li (sp.trans s.ge)).indexEquiv (Pi.basisFun ℂ (Fin N))).symm
  choose Λ l1 exists_square_decomposition_of_quartic exi_119 using fun k => (a (ε k)).2
  refine ⟨of fun i k => (a (ε k)).1 i, Λ, ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1
    (li.comp ε ε.injective))).ne_zero, Matrix.ext fun i k => ?_, l1, fun i j => ?_⟩
  · rw [mul_diagonal, mul_comm _ (Λ k)]
    exact congrFun (exists_square_decomposition_of_quartic k) i
  · cases j using Fin.cases with
    | zero => simpa [mul_apply, Fin.sum_univ_succ, eval_sum_elim_eq_algebra_map_mul] using is_dependent_over_set_mono_1 (h0 i) (le_expanded_bound_of_level_le 30 R)
    | succ k => simpa [mul_apply, Fin.sum_univ_succ, eval_sum_elim_eq_algebra_map_mul, mulVec, dotProduct] using exi_119 k i

section
variable {V : ValuationSubring ℂ} {p N : ℕ}
theorem mem_zero_locus_iff (c : ℤ) : V.valuation c ≤ 1 := (V.valuation_le_one_iff _).2 (intCast_mem V c)
theorem valuation_nat_cast_eq_one_of_ne_zero (c : ℕ) : V.valuation c ≤ 1 := (V.valuation_le_one_iff _).2 (natCast_mem V c)
theorem exists_orbit_parameters (h : p ∣ N) (e : V.valuation N = 1) : V.valuation p = 1 := by
  obtain ⟨q, rfl⟩ := h
  rw [Nat.cast_mul, map_mul] at e
  exact (valuation_nat_cast_eq_one_of_ne_zero p).antisymm (e.ge.trans (mul_le_of_le_one_right' (valuation_nat_cast_eq_one_of_ne_zero q)))
theorem valuation_nat_eq_one_of_comap_eq (h : p.Coprime N) (l : V.valuation p < 1) : V.valuation N = 1 := (valuation_nat_cast_eq_one_of_ne_zero N).eq_of_not_lt fun k => by
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 h
  have e : (a * p + b * N : ℂ) = 1 := by exact_mod_cast e
  have := V.valuation.map_add_lt (x := a * p) (y := b * N) ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' (mem_zero_locus_iff a)).trans_lt l))
    ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' (mem_zero_locus_iff b)).trans_lt k))
  simp [e] at this
theorem valuation_aeval_le_height_pow (h : ∀ p : ℕ, p.Prime → V.valuation p = 1) (z : 0 < N) : V.valuation N = 1 := by
  induction N using induction_on_primes with
  | zero => omega
  | one => simp
  | prime_mul p a k ih => rw [Nat.cast_mul, map_mul, h p k, ih (Nat.pos_of_mul_pos_left z), mul_one]
theorem level_coordinate_comparison (h : p.Prime) : ∃ V : ValuationSubring ℂ, V.valuation p < 1 := by
  obtain ⟨V, -, k⟩ := (Ideal.span {(p : (⊥ : Subring ℂ))}).image_subset_nonunits_valuationSubring (Ideal.span_singleton_ne_top fun u => by
    obtain ⟨⟨_, m⟩, e⟩ := u.exists_right_inv
    obtain ⟨n, rfl⟩ := Subring.mem_bot.1 m
    have e : (p * n : ℂ) = 1 := congrArg Subtype.val e
    exact h.not_dvd_one (Int.natCast_dvd_natCast.1 (Dvd.intro n (by exact_mod_cast e))))
  exact ⟨V, V.mem_nonunits_iff.1 (k ⟨_, Ideal.mem_span_singleton_self _, rfl⟩)⟩
end
def image_kernel_factorizations {Ω : Type} (O : Ω → ValuationSubring ℂ) : Filter Ω :=
  ⟨{s | ∃ N : ℕ, 0 < N ∧ ∀ ω, (O ω).valuation N = 1 → ω ∈ s}, ⟨1, one_pos, fun _ _ => trivial⟩,
    fun ⟨N, p, k⟩ l => ⟨N, p, fun ω e => l (k ω e)⟩, fun ⟨N, p, k⟩ ⟨N', p', k'⟩ => ⟨N * N', Nat.mul_pos p p', fun ω e =>
      ⟨k ω (exists_orbit_parameters (dvd_mul_right N N') e), k' ω (exists_orbit_parameters (dvd_mul_left N' N) e)⟩⟩⟩
variable {σ : Type} [Fintype σ] {𝓕 : Set ((σ → ℂ) → ℂ)} {f g : (σ → ℂ) → ℂ}
theorem affine_lie_morphism_of_torsion_fixed (h : GeneratedDegreeBound ℂ R f) : ∃ P : MvPolynomial σ Alg_100, ∀ x, f x = aeval x P := by
  obtain ⟨P, p, e⟩ := h ()
  obtain ⟨P, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap Alg_100 ℂ) (x := P)).2 fun c k => by
    obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 k
    obtain ⟨Q, q, -, -, z⟩ := p.2 μ
    exact ⟨⟨_, mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨Q, q, z⟩)⟩, rfl⟩
  exact ⟨rename (Prod.fst : σ × Unit → σ) P, fun x => ((e x).trans (eval_map _ _ _)).trans (aeval_rename _ x P).symm⟩
theorem valuation_polynomial_family_bound (hP : ∀ f ∈ insert g 𝓕, GeneratedDegreeBound ℂ R f) (h : ∀ x, (∀ i, IsAlgebraic ℚ (x i)) → (∀ f ∈ 𝓕, f x = 0) → g x = 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ V : ValuationSubring ℂ, V.valuation N = 1 →
      ∀ x, (∀ i, x i ∈ V) → (∀ f ∈ 𝓕, V.valuation (f x) < 1) → V.valuation (g x) < 1 := by
  obtain ⟨G, hG⟩ := affine_lie_morphism_of_torsion_fixed (hP g (.inl rfl))
  obtain ⟨N, is_compatible_lie_extension, k⟩ := aeval_eq_zero_of_vanishing (Ω := {ω : ValuationSubring ℂ × (σ → ℂ) // (∀ i, ω.2 i ∈ ω.1) ∧ ∀ f ∈ 𝓕, ω.1.valuation (f ω.2) < 1})
    (image_kernel_factorizations (·.1.1)) (·.1.1) (·.1.2) (fun N p => ⟨N, p, fun _ e => e⟩) (·.2.1) G fun x k => by
      rw [← map_eq_zero (algebraMap Alg_100 ℂ), ← aeval_algebraMap_apply, ← hG]
      refine h _ (fun i => mem_algebraicClosure_iff.1 (x i).2) fun f m => ?_
      obtain ⟨P, e⟩ := affine_lie_morphism_of_torsion_fixed (hP f (.inr m))
      rw [e, aeval_algebraMap_apply, k P (.of_forall fun ω => e _ ▸ ω.2.2 f m), map_zero]
  exact ⟨N, is_compatible_lie_extension, fun V e x a c => (congrArg V.valuation (hG x)).trans_lt (k ⟨(V, x), a, c⟩ e)⟩
theorem exists_monic_division_degree_bound (finite_closure_of_mul_sub_mul : K.finite_valuation_hypothesis) (b : ContainsSpecialLinear_1 R) (n : Fintype.card σ ≤ R) (hP : ∀ f ∈ insert g 𝓕, GeneratedDegreeBound ℂ R f) : valuation_subring_family_condition (A 1 R) fun V (_ : Unit) =>
    ∀ x, (∀ i, x i ∈ V) → (∀ f ∈ 𝓕, V.valuation (f x) < 1) → V.valuation (g x) < 1 := fun V _ V' _ q s x' a c => by
  have r : 1 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  have one : ZeroFreePolydisc R (C 1 : MvPolynomial (WeightedAutomorphyFactor.ι ℂ (σ → ℂ)) ℂ) := zero_free_polydisc_const (by simpa using exists_int_eq_coordinate (K := ℂ) (c := 1) (by simpa using r) r)
  have e1 : ∀ x : σ → ℂ, ev (K := ℂ) x (C 1) = 1 := fun x => eval_C 1
  obtain ⟨x, q⟩ := finite_closure_of_mul_sub_mul Unit (σ → ℂ) R b ((Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))).trans_le (Nat.zero_le R))
    ((Fintype.card_congr (Equiv.prodPUnit σ)).trans_le n) V' () V () (fun P Q p p' => (q P Q p p').symm) x'
  replace q : ∀ P Q, ZeroFreePolydisc R P → ZeroFreePolydisc R Q → (V'.1.valuation (ev x' P) ≤ V'.1.valuation (ev x' Q) ↔
    V.1.valuation (ev x P) ≤ V.1.valuation (ev x Q)) := equiv_snd_1 q
  have t : ∀ f ∈ insert g 𝓕, V'.1.valuation (f x') < 1 ↔ V.1.valuation (f x) < 1 := fun f m => by
    obtain ⟨P, p, e⟩ := hP f m ()
    replace e : ∀ x, ev x P = f x := fun x => (e x).symm
    simpa only [e, e1, Valuation.map_one, not_le] using (q _ _ one p).not
  refine (t g (.inl rfl)).2 (s x (fun i => ?_) fun f m => (t f (.inr m)).1 (c f m))
  obtain ⟨P, p, e⟩ : ∃ P, ZeroFreePolydisc R P ∧ ∀ x : σ → ℂ, ev (K := ℂ) x P = x i :=
    ⟨X (i, ()), zero_free_polydisc_variable r _, fun x => eval_X (f := WeightedAutomorphyFactor.e (K := ℂ) x) (i, ())⟩
  have := q _ _ p one
  simp only [e, e1, Valuation.map_one, ValuationSubring.valuation_le_one_iff] at this
  exact this.1 (a i)
theorem valuation_vanishing_transfer (finite_closure_of_mul_sub_mul : K.finite_valuation_hypothesis) (v1 : K.half_support_integral) (b : ContainsSpecialLinear_1 R) (n : Fintype.card σ ≤ R) (hP : ∀ f ∈ insert g 𝓕, GeneratedDegreeBound ℂ R f)
    (h : ∀ x, (∀ i, IsAlgebraic ℚ (x i)) → (∀ f ∈ 𝓕, f x = 0) → g x = 0) (O : ValuationSubring ℂ)
    (o : O.valuation ((A 9 R).factorial : ℂ) = 1) :
    ∀ x, (∀ i, x i ∈ O) → (∀ f ∈ 𝓕, O.valuation (f x) < 1) → O.valuation (g x) < 1 := by
  obtain ⟨N, is_compatible_lie_extension, hN⟩ := valuation_polynomial_family_bound hP h
  have norm_bound_operator_action := v1 _ _ (le_trans b (le_expanded_bound_of_level_le 1 R)) (exists_monic_division_degree_bound finite_closure_of_mul_sub_mul b n hP) fun c => by
    obtain ⟨p, l, k⟩ := Nat.exists_infinite_primes (c + N + 1)
    obtain ⟨V, v⟩ := level_coordinate_comparison k
    exact ⟨p, k, by omega, V, v, hN V (valuation_nat_eq_one_of_comap_eq (k.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt is_compatible_lie_extension (by omega))) v)⟩
  have l := valuation_bound_mono_3 (show 1 ≤ 9 by omega) R
  generalize A 1 R = a at norm_bound_operator_action l
  generalize A 9 R = a' at o l
  by_cases c : ∀ p : ℕ, p.Prime → O.valuation p = 1
  · exact hN O (valuation_aeval_le_height_pow c is_compatible_lie_extension)
  obtain ⟨p, c⟩ := not_forall.1 c
  obtain ⟨k, c⟩ := Classical.not_imp.1 c
  exact norm_bound_operator_action p k (not_le.1 fun u => c (exists_orbit_parameters (Nat.dvd_factorial k.pos (u.trans l)) o)) O ((valuation_nat_cast_eq_one_of_ne_zero p).lt_of_ne c)

end PolynomialMethods.weight_submonoid.PolynomialMatrixSpaces
