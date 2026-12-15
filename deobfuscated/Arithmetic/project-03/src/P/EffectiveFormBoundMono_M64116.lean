module
public import P.PrimePowerWindowBounds_M47525
public import P.WittGrowthTransport_M47356
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialRelations_11

open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 w_arith.AnalyticHypotheses w_arith.AbelianHeights_1 Fintype
open scoped Nat

variable {g : ℕ}

section Laws

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

private theorem bounded_integer_constant {σ : Type} {g : ℕ} (m : ℕ) (hm : m ≤ 2 ^ g) :
    Bounded_1 g (C (m : ℤ) : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.1 m (by simpa using hm)

private theorem bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  simpa using bounded_integer_constant (σ := σ) (g := g) 1 Nat.one_le_two_pow

private theorem bounded_mul_of_bounded_1 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem mv_polynomial_bounded_pow {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (k : ℕ) :
    Bounded_1 (k * g) (P ^ k) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem bounded_finset_sum_1 {σ τ : Type} {g : ℕ} (S : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ j ∈ S, Bounded_1 g (f j)) : Bounded_1 (g + S.card) (∑ j ∈ S, f j) :=
  ((bombieri_lang_height_conjecture_holds_1 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 S f hf).1

private theorem bounded_det_of_bounded_entries {σ τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ a b, Bounded_1 g (M a b)) :
    Bounded_1 (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : Alg_102 g y x)
    (hle : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨P, hP, hb, he⟩ := h
  exact ⟨P, hP, effective_form_bound_mono hle hb, he⟩

private theorem map_aeval_int {R S Λ : Type} [CommRing R] [CommRing S] (f : R →+* S) (w : Λ → R)
    (P : MvPolynomial Λ ℤ) : f (aeval w P) = aeval (fun l => f (w l)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp => simp [hp]

end Laws

section FiltrationBreakpoints

variable {G : ℕ → ℕ} (hG : Num_100 G) (s : ℕ)
include hG

private theorem le_iterate_succ_of_pow_bound {i x : ℕ} (h : x ≤ (G^[i] s + 2) ^ (G^[i] s + 2)) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact h.trans (hG.2 _)

private theorem maj_100 {i j : ℕ} (hij : i ≤ j) : G^[i] s ≤ G^[j] s := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans (le_iterate_succ_of_pow_bound hG s ?_)
    exact (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by omega) _)

private theorem le_iterate_of_le_of_le {i j x : ℕ} (hx : x ≤ G^[i] s) (hij : i ≤ j) : x ≤ G^[j] s :=
  hx.trans (maj_100 hG s hij)

private theorem common_iterate_bound {i x y : ℕ} (hx : x ≤ G^[i] s) (hy : y ≤ G^[i] s) : x ^ y ≤ G^[i + 1] s :=
  le_iterate_succ_of_pow_bound hG s ((Nat.pow_le_pow_left (by omega) y).trans (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem le_succ_iterate_of_sq_le {i x : ℕ} (hx : x ≤ (G^[i] s + 2) ^ 2) : x ≤ G^[i + 1] s :=
  le_iterate_succ_of_pow_bound hG s (hx.trans (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem add_le_iterate_succ_of_le_iterate_2 {i x y : ℕ} (hx : x ≤ G^[i] s) (hy : y ≤ G^[i] s) : x + y ≤ G^[i + 1] s :=
  le_succ_iterate_of_sq_le hG s (by nlinarith)

private theorem iterate_mul_iterate_le_succ {i x y : ℕ} (hx : x ≤ G^[i] s) (hy : y ≤ G^[i] s) : x * y ≤ G^[i + 1] s :=
  le_succ_iterate_of_sq_le hG s (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))

private theorem factorial_le_succ_iterate {i x : ℕ} (hx : x ≤ G^[i] s) : x ! ≤ G^[i + 1] s :=
  (Nat.factorial_le_pow x).trans (common_iterate_bound hG s hx hx)

private theorem window_twice_le_iterate {i : ℕ} (hi : 1 ≤ i) : 2 ≤ G^[i] s := by
  refine le_iterate_of_le_of_le hG s (i := 1) ?_ hi
  rw [Function.iterate_one]
  exact (Nat.le_add_left 2 s).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 s))

end FiltrationBreakpoints

section embedded_coordinate_family

private theorem uniform_independent_specialization {B B' J C : Type} [CommRing B] [CommRing B'] [Algebra ℚ B'] [Algebra B B']
    [Finite C] (v : J → C → B) {r N₀ : ℕ} (hN₀ : 0 < N₀)
    (h : ∀ (A : Type) [Field A] (x : B →+* A), (N₀ : A) ≠ 0 →
      ∃ β : Fin r → J, LinearIndependent A fun b j => x (v (β b) j)) :
    Ideal.span (Set.range fun p : (Fin r → J) × (Fin r → C) =>
      algebraMap B B' (Matrix.of fun a b => v (p.1 b) (p.2 a)).det) = ⊤ := by
  classical
  by_contra eva_108
  obtain ⟨𝔪, h_ne_224, hle⟩ := Ideal.exists_le_maximal _ eva_108
  let x : B →+* 𝔪.ResidueField := (algebraMap B' 𝔪.ResidueField).comp (algebraMap B B')
  have hN : (N₀ : 𝔪.ResidueField) ≠ 0 := by
    rw [← map_natCast ((algebraMap B' 𝔪.ResidueField).comp (algebraMap ℚ B')) N₀]
    exact (map_ne_zero _).mpr (by exact_mod_cast hN₀.ne')
  obtain ⟨β, hβ⟩ := h _ x hN
  obtain ⟨γ, hγ⟩ := exi_129 (fun b j => x (v (β b) j)) hβ
  apply hγ
  have hmem : algebraMap B B' (Matrix.of fun a b => v (β b) (γ a)).det ∈ 𝔪 :=
    hle (Ideal.subset_span ⟨(β, γ), rfl⟩)
  have h0 := (Ideal.algebraMap_residueField_eq_zero (I := 𝔪)).mpr hmem
  rw [← RingHom.comp_apply, RingHom.map_det] at h0
  exact h0

private theorem linear_independent_of_minor_ne_zero {B A J C : Type} [CommRing B] [Field A] (x : B →+* A)
    (v : J → C → B) {r : ℕ} (β : Fin r → J) (γ : Fin r → C)
    (h : x (Matrix.of fun a b => v (β b) (γ a)).det ≠ 0) :
    LinearIndependent A fun b j => x (v (β b) j) := by
  rw [RingHom.map_det] at h
  have hcols := Matrix.linearIndependent_cols_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  refine LinearIndependent.of_comp (LinearMap.funLeft A A γ) ?_
  have e : (LinearMap.funLeft A A γ) ∘ (fun b j => x (v (β b) j)) =
      fun b => Matrix.transpose (x.mapMatrix (Matrix.of fun a b => v (β b) (γ a))) b := by
    funext b a
    rfl
  rw [e]
  exact hcols

end embedded_coordinate_family

section Hull

variable {R K Λ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] (w : Λ → R) (h : R)

private abbrev extended_coordinates : Option Λ → K := fun o => o.elim (algebraMap R K h)⁻¹ fun l => algebraMap R K (w l)

private theorem algebra_map_mem_rat_adjoin_range (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R))
    (a : R) :
    algebraMap R K a ∈ rat_adjoin_range (extended_coordinates (K := K) w h) := by
  obtain ⟨P, rfl⟩ := hw a
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p l hp =>
    simpa using mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self (f := extended_coordinates (K := K) w h) (some l)))

private theorem inv_mem_rat_adjoin {N : ℕ} {d : R} (hd : algebraMap R K d = N * algebraMap R K h) :
    (algebraMap R K d)⁻¹ ∈ rat_adjoin_range (extended_coordinates (K := K) w h) := by
  rw [hd, mul_inv, ← map_natCast (algebraMap ℚ K), ← map_inv₀]
  exact mul_mem (Subalgebra.algebraMap_mem _ _)
    (Algebra.subset_adjoin (Set.mem_range_self (f := extended_coordinates (K := K) w h) none))

private theorem lattice_element_mem_rat_adjoin_range (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R))
    {N : ℕ} {d : R} (hd : algebraMap R K d = N * algebraMap R K h) (z : index_lattice (localization_relation_of_weighted_sum_eq_zero K d) K) :
    (z : K) ∈ rat_adjoin_range (extended_coordinates (K := K) w h) := by
  have hB : ∀ b : localization_relation_of_weighted_sum_eq_zero K d, (b : K) ∈ rat_adjoin_range (extended_coordinates (K := K) w h) := by
    rintro ⟨b, hb⟩
    change b ∈ _
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]
      exact inv_mem_rat_adjoin w h hd
    | algebraMap a => exact algebra_map_mem_rat_adjoin_range w h hw a
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  obtain ⟨z, hz⟩ := z
  change z ∈ _
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    change ((m : K))⁻¹ ∈ _
    rw [← map_natCast (algebraMap ℚ K), ← map_inv₀]
    exact Subalgebra.algebraMap_mem _ _
  | algebraMap b => exact hB b
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

end Hull

theorem polynomial_generators_specialization {R K Λ ι κ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] [Fintype Λ] [Fintype ι] [Fintype κ]
    (hinj : Function.Injective (algebraMap R K)) (w : Λ → R)
    (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R)) (y : ι → K) (hy : ∀ a, y a ≠ 0)
    {G : ℕ → ℕ} (hG : Num_100 G) (hA : polynomial_growth_condition_2 G) {s : ℕ}
    (log_height_le_of_size_bound : weighted_tuple_condition_1 s (Sum.elim (fun l => algebraMap R K (w l)) y)) (hκ : Fintype.card κ ≤ s)
    (H : κ → MvPolynomial Λ ℤ) (hH : ∀ i, Bounded_1 s (H i)) (h_ne_zero_173 : ∀ i, aeval w (H i) ≠ 0)
    {N : ℕ} (lie_103 : 0 < N) (hN : (G^[10] s)! ∣ N) (D : κ → R) (hD : ∀ i, D i = (N : R) * aeval w (H i))
    (hN' : N ∣ (G^[25] s)!) (i : κ) {ν : Type} [Fintype ν] (hgs : g ≤ s) (hν : Fintype.card ν ≤ s)
    (P : GeneratingPointData (localization_relation_of_weighted_sum_eq_zero K (D i)) ν g y)
    (P' : GeneratingPointData (index_lattice (localization_relation_of_weighted_sum_eq_zero K (D i)) K) ν g y) (hd : ∀ j f, P'.deriv j f = P.deriv j f)
    (hc : P'.index_eq = P.index_eq) (wed_100 : P'.volume = P.volume) (c₀ : ι) (hf : P'.is_admissible_coordinate c₀)
    [LinearOrder ι] (h_loc_12147 : coordinate_tuple_condition_1 (index_lattice (localization_relation_of_weighted_sum_eq_zero K (D i)) K) y)
    (hg' : coordinate_tuple_condition_2 (index_lattice (localization_relation_of_weighted_sum_eq_zero K (D i)) K) y)
    (h_loc_2874 : ∀ 𝔪 : Ideal (index_lattice (localization_relation_of_weighted_sum_eq_zero K (D i)) K), 𝔪.IsMaximal →
      ∃ s' : Algebra.adjoin (index_lattice (localization_relation_of_weighted_sum_eq_zero K (D i)) K) (Set.range y) →ₐ[index_lattice (localization_relation_of_weighted_sum_eq_zero K (D i)) K]
        index_lattice (localization_relation_of_weighted_sum_eq_zero K (D i)) K, s' ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    (h_mem_816 : ∀ (B' : Type) [CommRing B'] [Algebra (localization_relation_of_weighted_sum_eq_zero K (D i)) B'] (q m : ℕ), G^[20] s ≤ m →
      curve_open_pair_data.witt_growth_condition (curve_open_pair_data.tensor_mul_var (RingHom.ker (aeval (R := localization_relation_of_weighted_sum_eq_zero K (D i)) y)) (Unit →₀ B'))
      (curve_open_pair_data.tensor_degree_filtration (RingHom.ker (aeval (R := localization_relation_of_weighted_sum_eq_zero K (D i)) y)) (Unit →₀ B')) q m)
    (hp : Module.Projective (localization_relation_of_weighted_sum_eq_zero K (D i)) (local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (D i)) y (G^[20] s))) {r L : ℕ}
    (hr : Module.finrank (localization_relation_of_weighted_sum_eq_zero K (D i)) (local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (D i)) y (G^[20] s)) = r + 1)
    (l : Fin L → local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (D i)) y ((G^[20] s) + 2) →ₗ[localization_relation_of_weighted_sum_eq_zero K (D i)] localization_relation_of_weighted_sum_eq_zero K (D i))
    (V : Fin L → (Fin ((G^[20] s) + 2) → ι) → MvPolynomial Λ ℤ) (h_le_610 : L ≤ G^[40] s)
    (hVs : ∀ j γ, Bounded_1 (G^[40] s) (V j γ))
    (h_le_8551 : ∀ j γ, l j ⟨relation_term_combination y γ, monomial_mem_span_1 _ _ _⟩ = algebraMap R (localization_relation_of_weighted_sum_eq_zero K (D i)) (aeval w (V j γ)))
    (hsplit : ∃ t : Fin L → local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (D i)) y ((G^[20] s) + 2), ∀ u, u = ∑ j, l j u • t j)
    (h_loc_7392 : ∀ (E : Fin g → ν) (j : Fin g) (β : Fin (G^[20] s) → ι), ∃ (C : (Fin ((G^[20] s) + 2) → ι) → MvPolynomial Λ ℤ)
      (e m' : ℕ), (∀ γ, Bounded_1 (G^[30] s) (C γ)) ∧ e ≤ G^[30] s ∧ 0 < m' ∧ m' ∣ (G^[10] s)! ∧
      algebraMap R K ((m' : R) * aeval w (H i)) ^ e *
        (y c₀ ^ ((G^[20] s) + 2) * P.field E j (relation_term_combination y β / y c₀ ^ (G^[20] s))) =
        ∑ γ, algebraMap R K (aeval w (C γ)) * relation_term_combination y γ) :
    ∃ reduction_of_canonical_height_hypotheses : ℕ, 0 < reduction_of_canonical_height_hypotheses ∧ reduction_of_canonical_height_hypotheses ∣ (G^[60] s)! ∧ ∀ (A : Type) [Field A] (x : localization_relation_of_weighted_sum_eq_zero K (D i) →+* A), (reduction_of_canonical_height_hypotheses : A) ≠ 0 →
      ∃ β : Fin r → Fin (G^[20] s) → ι, LinearIndependent A fun b (j : (Fin g → ν) × Fin g × Fin L) => x (l j.2.2
        ⟨_, P.mem_error_cutoff_succ hy j.1 j.2.1 c₀ (monomial_mem_span_1 _ y (β b))⟩) := by
  classical
  obtain ⟨τ, _, yb, hind, hτ, hcard, hsize⟩ := log_height_le_of_size_bound
  rw [Fintype.card_sum] at hcard
  have h_loc_12551 : IsDomain R := hinj.isDomain _
  have hHK : algebraMap R K (aeval w (H i)) ≠ 0 := fun h0 => h_ne_zero_173 i (hinj (by rw [h0, map_zero]))
  have analytic_extension_condition_14 : (N : K) ≠ 0 := by exact_mod_cast lie_103.ne'
  have h_loc_18421 : algebraMap R K (D i) = N * algebraMap R K (aeval w (H i)) := by rw [hD, map_mul, map_natCast]
  have hD0 : D i ≠ 0 := fun h0 => mul_ne_zero analytic_extension_condition_14 hHK (by rw [← h_loc_18421, h0, map_zero])
  have : IsNoetherianRing R := isNoetherianRing_of_surjective _ _ (aeval w).toRingHom hw
  have : IsLocalization.Away (D i) (localization_relation_of_weighted_sum_eq_zero K (D i)) := localization_away_of_kernel hinj hD0
  have : IsNoetherianRing (localization_relation_of_weighted_sum_eq_zero K (D i)) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (D i)) _ inferInstance
  obtain ⟨N₀, hN₀, h_loc_21135⟩ := generating_point_base_change_1 hy P P' hd hc wed_100 c₀ hf h_loc_12147 hg' h_loc_2874 (n₀ := G^[20] s)
    (fun B' _ _ q m hm => tensor_variable_growth y (fun B'' _ _ => h_mem_816 B'' q m hm) B') le_rfl hp hr l hsplit
  set val : (Fin (G^[20] s) → ι) → (Fin g → ν) × Fin g × Fin L → localization_relation_of_weighted_sum_eq_zero K (D i) := fun β j => l j.2.2
    ⟨_, P.mem_error_cutoff_succ hy j.1 j.2.1 c₀ (monomial_mem_span_1 _ y β)⟩ with com_102
  have htop := uniform_independent_specialization (B' := index_lattice (localization_relation_of_weighted_sum_eq_zero K (D i)) K) val hN₀ h_loc_21135
  obtain ⟨c, hc1⟩ := Ideal.mem_span_range_iff_exists_fun.mp (htop ▸ Submodule.mem_top :
    (1 : index_lattice (localization_relation_of_weighted_sum_eq_zero K (D i)) K) ∈ _)
  choose ChainMatrixConditions e m' hC he h_ne_zero_258 hm' heq using h_loc_7392
  have hentry : ∀ β (j : (Fin g → ν) × Fin g × Fin L),
      algebraMap R (localization_relation_of_weighted_sum_eq_zero K (D i)) ((m' j.1 j.2.1 β : R) * aeval w (H i)) ^ e j.1 j.2.1 β * val β j =
        ∑ γ, algebraMap R (localization_relation_of_weighted_sum_eq_zero K (D i)) (aeval w (ChainMatrixConditions j.1 j.2.1 β γ)) *
          algebraMap R (localization_relation_of_weighted_sum_eq_zero K (D i)) (aeval w (V j.2.2 γ)) := by
    intro β j
    have hpc : algebraMap R (localization_relation_of_weighted_sum_eq_zero K (D i)) ((m' j.1 j.2.1 β : R) * aeval w (H i)) ^ e j.1 j.2.1 β •
        (⟨_, P.mem_error_cutoff_succ hy j.1 j.2.1 c₀ (monomial_mem_span_1 _ y β)⟩ :
          local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (D i)) y (G^[20] s + 2)) =
        ∑ γ, algebraMap R (localization_relation_of_weighted_sum_eq_zero K (D i)) (aeval w (ChainMatrixConditions j.1 j.2.1 β γ)) •
          (⟨relation_term_combination y γ, monomial_mem_span_1 _ _ _⟩ : local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (D i)) y (G^[20] s + 2)) := by
      apply Subtype.ext
      rw [Submodule.coe_smul, Submodule.coe_sum]
      simp only [Submodule.coe_smul, Algebra.smul_def, map_pow]
      exact heq j.1 j.2.1 β
    have := congrArg (l j.2.2) hpc
    simp only [map_smul, map_sum, h_le_8551, smul_eq_mul] at this
    exact this
  let matrix_family_regular_at : MvPolynomial Λ ℤ := MvPolynomial.C (((G^[10] s)! : ℕ) : ℤ) * H i
  let Q : (Fin (G^[20] s) → ι) → (Fin g → ν) × Fin g × Fin L → MvPolynomial Λ ℤ := fun β j =>
    matrix_family_regular_at ^ (G^[30] s - e j.1 j.2.1 β) * MvPolynomial.C ((((G^[10] s)! / m' j.1 j.2.1 β : ℕ) : ℤ) ^ e j.1 j.2.1 β) *
      ∑ γ, ChainMatrixConditions j.1 j.2.1 β γ * V j.2.2 γ
  have hQ : ∀ β j, algebraMap R (localization_relation_of_weighted_sum_eq_zero K (D i)) (aeval w matrix_family_regular_at) ^ G^[30] s * val β j =
      algebraMap R (localization_relation_of_weighted_sum_eq_zero K (D i)) (aeval w (Q β j)) := by
    intro β j
    obtain ⟨q, hq⟩ := hm' j.1 j.2.1 β
    obtain ⟨k, hk⟩ : ∃ k, G^[30] s = k + e j.1 j.2.1 β := ⟨_, (Nat.sub_add_cancel (he _ _ _)).symm⟩
    have height_ratio_le : (G^[10] s)! / m' j.1 j.2.1 β = q := by rw [hq, Nat.mul_div_cancel_left _ (h_ne_zero_258 _ _ _)]
    have h1 := hentry β j
    simp only [Q, matrix_family_regular_at]
    rw [height_ratio_le, hk, Nat.add_sub_cancel, hq]
    simp only [map_mul, map_pow, map_sum, Nat.cast_mul, map_natCast] at h1 ⊢
    linear_combination ((((m' j.1 j.2.1 β : ℕ) : localization_relation_of_weighted_sum_eq_zero K (D i)) * (q : localization_relation_of_weighted_sum_eq_zero K (D i)) *
      algebraMap R (localization_relation_of_weighted_sum_eq_zero K (D i)) (aeval w (H i))) ^ k * (q : localization_relation_of_weighted_sum_eq_zero K (D i)) ^ e j.1 j.2.1 β) * h1
  let h_loc_343 := (Fin r → Fin (G^[20] s) → ι) × (Fin r → (Fin g → ν) × Fin g × Fin L)
  let minor : h_loc_343 → localization_relation_of_weighted_sum_eq_zero K (D i) := fun p => (Matrix.of fun a b => val (p.1 b) (p.2 a)).det
  let h_loc_11343 : h_loc_343 → MvPolynomial Λ ℤ := fun p => (Matrix.of fun a b => Q (p.1 b) (p.2 a)).det
  have h_loc_8800 : ∀ p, algebraMap R (localization_relation_of_weighted_sum_eq_zero K (D i)) (aeval w matrix_family_regular_at) ^ (G^[30] s * r) * minor p =
      algebraMap R (localization_relation_of_weighted_sum_eq_zero K (D i)) (aeval w (h_loc_11343 p)) := by
    intro p
    have e1 : ((algebraMap R (localization_relation_of_weighted_sum_eq_zero K (D i))).comp (aeval w).toRingHom).mapMatrix
        (Matrix.of fun a b => Q (p.1 b) (p.2 a)) =
        (algebraMap R (localization_relation_of_weighted_sum_eq_zero K (D i)) (aeval w matrix_family_regular_at) ^ G^[30] s) • Matrix.of fun a b => val (p.1 b) (p.2 a) := by
      refine Matrix.ext fun a b => ?_
      exact (hQ (p.1 b) (p.2 a)).symm
    have e2 := congrArg Matrix.det e1
    rw [← RingHom.map_det, Matrix.det_smul, Fintype.card_fin, ← pow_mul] at e2
    exact e2.symm
  have hΛ : Fintype.card Λ ≤ s := by omega
  have hι : Fintype.card ι ≤ s := by omega
  have h_loc_17994 : ∀ l', Alg_102 s yb (algebraMap R K (w l')) := fun l' => hsize (Sum.inl l')
  have log_height_rat_cast_le_1 := hA.1.1.2.1
  have h_loc_21071 := hA.2.2.2.1
  have h_le_7653 : r + 1 ≤ Fintype.card ι ^ G^[20] s := by
    have hpc : local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (D i)) y (G^[20] s) =
        Submodule.span (localization_relation_of_weighted_sum_eq_zero K (D i)) (Set.range fun β : Fin (G^[20] s) → ι => relation_term_combination y β) :=
      le_antisymm (cutoff_le_span_relation_terms y _)
        (Submodule.span_le.mpr (by rintro _ ⟨β, rfl⟩; exact monomial_mem_span_1 _ y β))
    rw [← hr, hpc]
    exact (finrank_range_le_card (R := localization_relation_of_weighted_sum_eq_zero K (D i)) fun β : Fin (G^[20] s) → ι => relation_term_combination y β).trans_eq
      (by rw [Fintype.card_fun, Fintype.card_fin])
  set coordinate_valuation := G^[30] s * ((G^[10] s)! + s) + (G^[10] s)! ^ G^[30] s +
    (G^[30] s + G^[40] s + Fintype.card (Fin (G^[20] s + 2) → ι)) with h_loc_7537
  have h_loc_16885 : Bounded_1 ((G^[10] s)! + s) matrix_family_regular_at :=
    bounded_mul_of_bounded_1 (bounded_integer_constant _ Nat.lt_two_pow_self.le) (hH i)
  have hQb : ∀ β j, Bounded_1 coordinate_valuation (Q β j) := by
    intro β j
    have h1 := effective_form_bound_mono (Nat.mul_le_mul_right _ (Nat.sub_le (G^[30] s) (e j.1 j.2.1 β)))
      (mv_polynomial_bounded_pow h_loc_16885 (G^[30] s - e j.1 j.2.1 β))
    have h2 : Bounded_1 ((G^[10] s)! ^ G^[30] s)
        (MvPolynomial.C ((((G^[10] s)! / m' j.1 j.2.1 β : ℕ) : ℤ) ^ e j.1 j.2.1 β) : MvPolynomial Λ ℤ) := by
      have hle : ((G^[10] s)! / m' j.1 j.2.1 β) ^ e j.1 j.2.1 β ≤ 2 ^ ((G^[10] s)! ^ G^[30] s) :=
        ((Nat.pow_le_pow_left (Nat.div_le_self _ _) _).trans
          (Nat.pow_le_pow_right (Nat.factorial_pos _) (he _ _ _))).trans Nat.lt_two_pow_self.le
      have := bounded_integer_constant (σ := Λ) _ hle
      rwa [Nat.cast_pow] at this
    have h3 := bounded_finset_sum_1 Finset.univ (fun γ => ChainMatrixConditions j.1 j.2.1 β γ * V j.2.2 γ)
      (fun γ _ => bounded_mul_of_bounded_1 (hC j.1 j.2.1 β γ) (hVs j.2.2 γ))
    rw [Finset.card_univ] at h3
    exact bounded_mul_of_bounded_1 (bounded_mul_of_bounded_1 h1 h2) h3
  set exists_uniform_exponent_for_matrix_coefficients := r * (coordinate_valuation + r) + s with h_loc_6259
  have h_loc_3110 : ∀ p, Bounded_1 exists_uniform_exponent_for_matrix_coefficients (h_loc_11343 p) := fun p => by
    have := bounded_det_of_bounded_entries (Matrix.of fun a b => Q (p.1 b) (p.2 a)) fun a b => hQb _ _
    rw [Fintype.card_fin] at this
    exact effective_form_bound_mono (Nat.le_add_right _ _) this
  let E : FinitelyIndexedField := FinitelyIndexedField.mk K τ yb hind
  have h_le_1879 : s ≤ exists_uniform_exponent_for_matrix_coefficients := Nat.le_add_left _ _
  have h_loc_3659 : ∀ p, Alg_102 (G exists_uniform_exponent_for_matrix_coefficients) yb (aeval (fun l' => algebraMap R K (w l')) (h_loc_11343 p)) := fun p =>
    (log_height_rat_cast_le_1 E exists_uniform_exponent_for_matrix_coefficients Λ).1 (fun l' => algebraMap R K (w l')) _ (fun l' => alg_111 (h_loc_17994 l') h_le_1879)
      ⟨h_loc_11343 p, 1, h_loc_3110 p, bounded_of_variable_or_constant exists_uniform_exponent_for_matrix_coefficients, by simp, by simp⟩
  have h_loc_4279 : aeval (fun l' => algebraMap R K (w l')) (H i) = algebraMap R K (aeval w (H i)) :=
    (map_aeval_int _ _ _).symm
  have h_loc_17498 : Alg_102 (G s) yb (algebraMap R K (aeval w (H i)))⁻¹ :=
    (log_height_rat_cast_le_1 E s Λ).1 (fun l' => algebraMap R K (w l')) _ h_loc_17994
      ⟨1, H i, bounded_of_variable_or_constant s, hH i, by rw [h_loc_4279]; exact hHK, by rw [h_loc_4279, mul_inv_cancel₀ hHK, map_one]⟩
  have h_loc_13925 : Alg_102 (G s) yb (1 : K) :=
    (log_height_rat_cast_le_1 E s Λ).1 (fun l' => algebraMap R K (w l')) _ h_loc_17994
      ⟨1, 1, bounded_of_variable_or_constant s, bounded_of_variable_or_constant s, by simp, by simp⟩
  set g' := G exists_uniform_exponent_for_matrix_coefficients + G s + Fintype.card h_loc_343 + s + 1 with hg'
  have h_le_3485 : s ≤ G s := (Nat.le_add_right s 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 s))
  have h_loc_23889 : algebraMap R K (aeval w matrix_family_regular_at) = ((G^[10] s)! : ℕ) * algebraMap R K (aeval w (H i)) := by
    simp [matrix_family_regular_at]
  have h_ne_zero_1214 : algebraMap R K (aeval w matrix_family_regular_at) ≠ 0 := by
    rw [h_loc_23889]
    exact mul_ne_zero (by exact_mod_cast (Nat.factorial_pos _).ne') hHK
  have h_loc_2970 : ∀ p, aeval (fun l' => algebraMap R K (w l')) (h_loc_11343 p) =
      algebraMap R K (aeval w matrix_family_regular_at) ^ (G^[30] s * r) * (minor p : K) := by
    intro p
    rw [← map_aeval_int, show algebraMap R K (aeval w (h_loc_11343 p)) =
      ((algebraMap R (localization_relation_of_weighted_sum_eq_zero K (D i)) (aeval w (h_loc_11343 p)) : localization_relation_of_weighted_sum_eq_zero K (D i)) : K) from rfl, ← h_loc_8800 p]
    rfl
  have h_le_8713 : ∑ p, (c p : K) * (minor p : K) = 1 := by
    have := congrArg (fun z : index_lattice (localization_relation_of_weighted_sum_eq_zero K (D i)) K => (z : K)) hc1
    simpa using this
  obtain ⟨reduction_of_canonical_height_hypotheses, a, h_ne_zero_677, h_le_5812, -, h_arg_10525⟩ := h_loc_21071 E g' (Option Λ) h_loc_343 Unit
    (extended_coordinates (K := K) w (aeval w (H i))) (fun q => aeval (fun l' => algebraMap R K (w l')) (h_loc_11343 q.1))
    (fun _ => (1 : K))
    ⟨hτ.trans (by omega), by simp [Fintype.card_option]; omega, fun o => by
      cases o with
      | none => exact alg_111 h_loc_17498 (by omega)
      | some l' => exact alg_111 (h_loc_17994 l') (by omega)⟩
    ⟨hτ.trans (by omega), by simp; omega, fun q => alg_111 (h_loc_3659 q.1) (by omega)⟩
    ⟨hτ.trans (by omega), by simp; omega, fun _ => alg_111 h_loc_13925 (by omega)⟩ (by omega)
    ⟨fun p => ⟨(c p : K) * (algebraMap R K (aeval w matrix_family_regular_at) ^ (G^[30] s * r))⁻¹,
      mul_mem (lattice_element_mem_rat_adjoin_range w _ hw h_loc_18421 (c p))
        (by rw [← inv_pow]; exact pow_mem (inv_mem_rat_adjoin w _ h_loc_23889) _)⟩, fun _ => by
      simp only [h_loc_2970]
      rw [← h_le_8713]
      refine Finset.sum_congr rfl fun p _ => ?_
      field_simp⟩
  have h_loc_9611 : g' ≤ G^[51] s := by
    have L' := fun {i j x : ℕ} (hx : x ≤ G^[i] s) (hij : i ≤ j) => le_iterate_of_le_of_le hG s hx hij
    have hs0 : s ≤ G^[0] s := le_rfl
    have first_period_eq : (G^[10] s)! ≤ G^[11] s := factorial_le_succ_iterate hG s le_rfl
    have h_mem_12 : (G^[10] s)! + s ≤ G^[12] s := add_le_iterate_succ_of_le_iterate_2 hG s first_period_eq (L' hs0 (by norm_num))
    have hA1 : G^[30] s * ((G^[10] s)! + s) + (G^[10] s)! ^ G^[30] s ≤ G^[32] s :=
      add_le_iterate_succ_of_le_iterate_2 hG s (iterate_mul_iterate_le_succ hG s le_rfl (L' h_mem_12 (by norm_num)))
        (common_iterate_bound hG s (L' first_period_eq (by norm_num)) le_rfl)
    have hn2 : G^[20] s + 2 ≤ G^[21] s := add_le_iterate_succ_of_le_iterate_2 hG s le_rfl (window_twice_le_iterate hG s (by norm_num))
    have hγ : Fintype.card (Fin (G^[20] s + 2) → ι) ≤ G^[22] s := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact common_iterate_bound hG s (L' (hι.trans hs0) (by norm_num)) hn2
    have h_le_1225 : coordinate_valuation ≤ G^[43] s :=
      add_le_iterate_succ_of_le_iterate_2 hG s (L' hA1 (by norm_num))
        (add_le_iterate_succ_of_le_iterate_2 hG s (add_le_iterate_succ_of_le_iterate_2 hG s (L' le_rfl (by norm_num)) le_rfl) (L' hγ (by norm_num)))
    have hβ : Fintype.card ι ^ G^[20] s ≤ G^[21] s := common_iterate_bound hG s (L' (hι.trans hs0) (by norm_num)) le_rfl
    have hr' : r ≤ G^[21] s := by omega
    have h_le_4337 : exists_uniform_exponent_for_matrix_coefficients ≤ G^[46] s :=
      add_le_iterate_succ_of_le_iterate_2 hG s (iterate_mul_iterate_le_succ hG s (L' hr' (by norm_num))
        (add_le_iterate_succ_of_le_iterate_2 hG s h_le_1225 (L' hr' (by norm_num)))) (L' hs0 (by norm_num))
    have h_le_5555 : G exists_uniform_exponent_for_matrix_coefficients ≤ G^[47] s := by
      rw [Function.iterate_succ_apply']
      exact hG.1 h_le_4337
    have h_le_5055 : G s ≤ G^[47] s := L' (by rw [Function.iterate_one]) (by norm_num)
    have hMI : Fintype.card h_loc_343 ≤ G^[44] s := by
      simp only [h_loc_343, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      have h_le_7643 : Fintype.card ν ^ g ≤ G^[1] s := common_iterate_bound hG s (hν.trans hs0) (hgs.trans hs0)
      have h_mem_2490 : g * L ≤ G^[41] s := iterate_mul_iterate_le_succ hG s (L' (hgs.trans hs0) (by norm_num)) h_le_610
      have hcol : Fintype.card ν ^ g * (g * L) ≤ G^[42] s := iterate_mul_iterate_le_succ hG s (L' h_le_7643 (by norm_num)) h_mem_2490
      exact iterate_mul_iterate_le_succ hG s (common_iterate_bound hG s (L' hβ (by norm_num)) (L' hr' (by norm_num)))
        (common_iterate_bound hG s hcol (L' hr' (by norm_num)))
    exact add_le_iterate_succ_of_le_iterate_2 hG s (add_le_iterate_succ_of_le_iterate_2 hG s (add_le_iterate_succ_of_le_iterate_2 hG s (add_le_iterate_succ_of_le_iterate_2 hG s h_le_5555 h_le_5055)
      (L' hMI (by norm_num))) (L' hs0 (by norm_num)))
      (L' (i := 1) (one_le_two.trans (window_twice_le_iterate hG s le_rfl)) (by norm_num))
  refine ⟨reduction_of_canonical_height_hypotheses, h_ne_zero_677, Nat.dvd_factorial h_ne_zero_677 (h_le_5812.trans ?_), fun A _ x hx => ?_⟩
  · calc G g' ≤ G (G^[51] s) := hG.1 h_loc_9611
      _ = G^[52] s := (Function.iterate_succ_apply' G 51 s).symm
      _ ≤ G^[60] s := maj_100 hG s (by norm_num)
  by_contra szp_100
  have house_zero_2 : ∀ p : h_loc_343, x (minor p) = 0 := fun p => by
    by_contra hp
    exact szp_100 ⟨p.1, linear_independent_of_minor_ne_zero x val p.1 p.2 hp⟩
  let h_loc_23349 : localization_relation_of_weighted_sum_eq_zero K (D i) := (N : localization_relation_of_weighted_sum_eq_zero K (D i)) *
    ⟨(algebraMap R K (D i))⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let h_loc_20493 : Option Λ → localization_relation_of_weighted_sum_eq_zero K (D i) := fun o => o.elim h_loc_23349 fun l' => algebraMap R (localization_relation_of_weighted_sum_eq_zero K (D i)) (w l')
  have hwB : (fun o => algebraMap (localization_relation_of_weighted_sum_eq_zero K (D i)) K (h_loc_20493 o)) = extended_coordinates (K := K) w (aeval w (H i)) := by
    funext o
    cases o with
    | none =>
      change (N : K) * (algebraMap R K (D i))⁻¹ = (algebraMap R K (aeval w (H i)))⁻¹
      rw [h_loc_18421]
      field_simp
    | some l' => rfl
  have h_loc_1321 : (reduction_of_canonical_height_hypotheses : localization_relation_of_weighted_sum_eq_zero K (D i)) = ∑ p : h_loc_343, aeval h_loc_20493 (a p) *
      (algebraMap R (localization_relation_of_weighted_sum_eq_zero K (D i)) (aeval w matrix_family_regular_at) ^ (G^[30] s * r) * minor p) := by
    apply FaithfulSMul.algebraMap_injective (localization_relation_of_weighted_sum_eq_zero K (D i)) K
    have := h_arg_10525 ()
    rw [mul_one] at this
    rw [map_natCast, map_sum, this]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, map_aeval_int, hwB, h_loc_2970 p]
    rfl
  apply hx
  rw [← map_natCast x, h_loc_1321, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_mul, map_mul, house_zero_2 p, mul_zero, mul_zero]

end w_arith.AbelianHeights_1.PolynomialRelations_11
