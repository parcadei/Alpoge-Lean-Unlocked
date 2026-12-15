module
public import P.Core_M86779

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1

namespace polynomial_growth_transfer

open Polynomial in
def single_variable_substitution {L J : Type} [Field L] [DecidableEq J] (j₀ : J) : MvPolynomial J L →ₐ[L] (MvPolynomial J L)[X] :=
  MvPolynomial.aeval fun j => C (MvPolynomial.X j) + if j = j₀ then X else 0

section CommonModulusApproximation_1
variable {L M J : Type} [Field L] [CharZero L] (S' : MultigradedRadiusFiltration (MvPolynomial J L) M) (w : M → ℤ)

def weighted_coefficient_condition_1 (f : Polynomial (MvPolynomial J L)) (α : M → ℤ) (ρ : ℝ) : Prop :=
  ∀ i : ℕ, f.coeff i ∈ S'.V (α + i • w) ρ

theorem weighted_substitution_sum {ι : Type} (s : Finset ι) (f : ι → Polynomial (MvPolynomial J L)) {α : M → ℤ} {ρ : ℝ}
    (hf : ∀ k ∈ s, weighted_coefficient_condition_1 S' w (f k) α ρ) : weighted_coefficient_condition_1 S' w (∑ k ∈ s, f k) α ρ := fun i => by
  rw [Polynomial.finsetSum_coeff]
  exact Submodule.sum_mem _ fun k hk => hf k hk i

theorem filtered_mul {f g : Polynomial (MvPolynomial J L)} {α β : M → ℤ} {ρ σ : ℝ}
    (hf : weighted_coefficient_condition_1 S' w f α ρ) (hg : weighted_coefficient_condition_1 S' w g β σ) : weighted_coefficient_condition_1 S' w (f * g) (α + β) (ρ + σ) := by
  intro i
  rw [Polynomial.coeff_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hx' : x.1 + x.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have key : α + x.1 • w + (β + x.2 • w) = α + β + i • w := by
    rw [← hx', add_smul]
    abel
  have := S'.mul_mem _ _ _ _ _ _ (hf x.1) (hg x.2)
  rwa [key] at this

end CommonModulusApproximation_1

section Shift
variable {L M J : Type} [Field L] [CharZero L] [DecidableEq J] (S : MultigradedRadiusFiltration L M) (wt : J → M → ℤ)
  (S' : MultigradedRadiusFiltration (MvPolynomial J L) M) (hS' : ∀ α ρ H, H ∈ S'.V α ρ ↔ S.Poly wt H α ρ) (j₀ : J)
include hS'

theorem constant_mem_weighted_space {a : L} {α : M → ℤ} {ρ : ℝ} (ha : a ∈ S.V α ρ) : MvPolynomial.C a ∈ S'.V α ρ := by
  rw [hS']
  intro β
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h
    simpa using ha
  · exact zero_mem _

theorem variable_mem_neg_weight (j : J) : MvPolynomial.X j ∈ S'.V (-wt j) 0 := by
  rw [hS']
  intro β
  rw [MvPolynomial.coeff_X]
  split_ifs with h
  · subst h
    rw [Finsupp.sum_single_index (by simp)]
    simpa using S.one_mem
  · exact zero_mem _

theorem weighted_substitution_const {a : L} {α : M → ℤ} {ρ : ℝ} (ha : a ∈ S.V α ρ) :
    weighted_coefficient_condition_1 S' (wt j₀) (single_variable_substitution j₀ (MvPolynomial.C a)) α ρ := by
  intro i
  rw [single_variable_substitution, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq,
    Polynomial.coeff_C]
  split_ifs with h
  · subst h
    simpa using constant_mem_weighted_space S wt S' hS' ha
  · exact zero_mem _

theorem weighted_substitution_variable (j : J) : weighted_coefficient_condition_1 S' (wt j₀) (single_variable_substitution j₀ (MvPolynomial.X j)) (-wt j) 0 := by
  intro i
  rw [single_variable_substitution, MvPolynomial.aeval_X, Polynomial.coeff_add, Polynomial.coeff_C]
  by_cases hj : j = j₀
  · subst hj
    simp only [ite_true, Polynomial.coeff_X]
    rcases i with _ | _ | i
    · simpa using variable_mem_neg_weight S wt S' hS' j
    · simpa using S'.one_mem
    · simp
  · simp only [hj, ite_false, Polynomial.coeff_zero, add_zero]
    split_ifs with h
    · subst h
      simpa using variable_mem_neg_weight S wt S' hS' j
    · exact zero_mem _

theorem weighted_substitution_pow (j : J) (k : ℕ) :
    weighted_coefficient_condition_1 S' (wt j₀) (single_variable_substitution j₀ (MvPolynomial.X j ^ k)) (-(k • wt j)) 0 := by
  induction k with
  | zero =>
    intro i
    rw [pow_zero, map_one, Polynomial.coeff_one]
    split_ifs with h
    · subst h
      simpa using S'.one_mem
    · exact zero_mem _
  | succ k ih =>
    have := filtered_mul S' (wt j₀) ih (weighted_substitution_variable S wt S' hS' j₀ j)
    rw [pow_succ, map_mul]
    convert this using 1
    · rw [succ_nsmul]
      abel
    · simp

theorem weighted_substitution_monomial (β : J →₀ ℕ) {a : L} {α : M → ℤ} {ρ : ℝ}
    (ha : a ∈ S.V (α + β.sum fun j k => k • wt j) ρ) :
    weighted_coefficient_condition_1 S' (wt j₀) (single_variable_substitution j₀ (MvPolynomial.monomial β a)) α ρ := by
  have height_bound_prod : ∀ s : Finset J, weighted_coefficient_condition_1 S' (wt j₀)
      (single_variable_substitution j₀ (∏ j ∈ s, MvPolynomial.X j ^ β j)) (-(∑ j ∈ s, β j • wt j)) 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro i
      rw [Finset.prod_empty, map_one, Polynomial.coeff_one]
      split_ifs with h
      · subst h
        simpa using S'.one_mem
      · exact zero_mem _
    | insert j s hj ih =>
      have := filtered_mul S' (wt j₀) (weighted_substitution_pow S wt S' hS' j₀ j (β j)) ih
      rw [Finset.prod_insert hj, map_mul, Finset.sum_insert hj]
      convert this using 1
      · abel
      · simp
  have := filtered_mul S' (wt j₀) (weighted_substitution_const S wt S' hS' j₀ ha) (height_bound_prod β.support)
  have e1 : (α + β.sum fun j k => k • wt j) + -∑ j ∈ β.support, β j • wt j = α := by
    rw [Finsupp.sum]
    abel
  rw [e1, add_zero] at this
  rw [MvPolynomial.monomial_eq, map_mul]
  exact this

theorem poly_single_variable_substitution {H : MvPolynomial J L} {α : M → ℤ} {ρ : ℝ} (hH : S.Poly wt H α ρ) :
    weighted_coefficient_condition_1 S' (wt j₀) (single_variable_substitution j₀ H) α ρ := by
  rw [← MvPolynomial.support_sum_monomial_coeff H, map_sum]
  exact weighted_substitution_sum S' _ _ _ fun β _ => weighted_substitution_monomial S wt S' hS' j₀ β (hH β)

end Shift


section Resultant
variable {L M J : Type} [Field L] [CharZero L] (S' : MultigradedRadiusFiltration (MvPolynomial J L) M) (w : M → ℤ)

theorem sum_range_even_odd (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), i = n ^ 2 + 2 * ∑ i ∈ Finset.range n, i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem sum_fin_double_eq_square_add_twice_sum (n : ℕ) :
    ∑ i : Fin (n + n), ((i : ℕ) : ℤ) = (n : ℤ) ^ 2 + 2 * ∑ i : Fin n, ((i : ℕ) : ℤ) := by
  have h := sum_range_even_odd n
  rw [two_mul n, ← Fin.sum_univ_eq_sum_range (fun i => i) (n + n),
    ← Fin.sum_univ_eq_sum_range (fun i => i) n] at h
  exact_mod_cast h

theorem coeff_mul_mem (hD : det_mem_weighted_filtration) {f g : Polynomial (MvPolynomial J L)} (n : ℕ) {α : M → ℤ} {ρ : ℝ}
    (hf : weighted_coefficient_condition_1 S' w f α ρ) (hg : weighted_coefficient_condition_1 S' w g α ρ) :
    Polynomial.resultant f g n n ∈ S'.V ((2 * n) • α + n ^ 2 • w) (2 * n * ρ) := by
  have h := hD (MvPolynomial J L) M S' (Fin (n + n)) (Polynomial.sylvester f g n n)
    (fun i => (i : ℕ) • w)
    (fun j => α - (Fin.addCases (motive := fun _ => ℕ) (fun j₁ : Fin n => (j₁ : ℕ)) (fun j₁ : Fin n => (j₁ : ℕ)) j) • w)
    (fun _ => 0) (fun _ => ρ) ?_
  · rw [Polynomial.resultant]
    convert h using 2
    · funext m
      simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, sum_fin_double_eq_square_add_twice_sum, Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      push_cast
      simp only [nsmul_eq_mul]
      push_cast
      ring
    · simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  · intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, zero_add]
      split_ifs with hi
      · have e : (i : ℕ) • w + (α - (j₁ : ℕ) • w) = α + ((i : ℕ) - j₁) • w := by
          have : (i : ℕ) • w = ((i : ℕ) - j₁) • w + (j₁ : ℕ) • w := by
            rw [← add_smul, Nat.sub_add_cancel hi.1]
          rw [this]
          abel
        rw [e]
        exact hg _
      · exact zero_mem _
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, zero_add]
      split_ifs with hi
      · have e : (i : ℕ) • w + (α - (j₁ : ℕ) • w) = α + ((i : ℕ) - j₁) • w := by
          have : (i : ℕ) • w = ((i : ℕ) - j₁) • w + (j₁ : ℕ) • w := by
            rw [← add_smul, Nat.sub_add_cancel hi.1]
          rw [this]
          abel
        rw [e]
        exact hf _
      · exact zero_mem _

end Resultant

section ThetaRelationEmbedding
variable {L J : Type} [Field L] [Fintype J] [DecidableEq J] {g : ℕ}

def linear_substitution (u : J → Fin g → L) : MvPolynomial (Fin g) L →+* MvPolynomial J L :=
  (MvPolynomial.aeval fun a => ∑ j, MvPolynomial.C (u j a) * MvPolynomial.X j :
    MvPolynomial (Fin g) L →ₐ[L] MvPolynomial J L).toRingHom

theorem directional_polynomial_translation (u : J → Fin g → L) (v : Fin g → L) (j₀ : J) (hu : u j₀ = v)
    (H : MvPolynomial (Fin g) L) :
    (w_arith.tower_pairing_criterion.directional_polynomial v H).map (linear_substitution u) = single_variable_substitution j₀ (map_of_equiv_add_smul u H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [w_arith.tower_pairing_criterion.directional_polynomial, map_of_equiv_add_smul, single_variable_substitution, linear_substitution]
  | add p q hp hq =>
    rw [w_arith.tower_pairing_criterion.directional_polynomial, map_of_equiv_add_smul] at hp hq ⊢
    rw [map_add, Polynomial.map_add, hp, hq, map_add, map_add]
  | mul_X p a hp =>
    rw [w_arith.tower_pairing_criterion.directional_polynomial, map_of_equiv_add_smul] at hp ⊢
    rw [map_mul, Polynomial.map_mul, hp, map_mul, map_mul]
    congr 1
    simp [single_variable_substitution, linear_substitution, mul_add, Finset.sum_add_distrib, mul_ite, Finset.sum_ite_eq', hu,
      Polynomial.C_mul]

theorem single_variable_substitution_shift_pair (u : J → Fin g → L) (v : Fin g → L) (j₀ : J) (hu : u j₀ = v) (n : ℕ)
    (H₁ H₂ : MvPolynomial (Fin g) L) :
    map_of_equiv_add_smul u (w_arith.tower_pairing_criterion.directional_polynomial_pair n v H₁ H₂) =
      Polynomial.resultant (single_variable_substitution j₀ (map_of_equiv_add_smul u H₁)) (single_variable_substitution j₀ (map_of_equiv_add_smul u H₂)) n n := by
  rw [← directional_polynomial_translation u v j₀ hu, ← directional_polynomial_translation u v j₀ hu, Polynomial.resultant_map_map]
  rfl

end ThetaRelationEmbedding


section is_unramified_extension_1
variable {L Ω σ : Type} [Field L] [CharZero L] [Field Ω] [Algebra L Ω]

omit [CharZero L] in
theorem eval_affine_line (H : MvPolynomial σ L) (z : σ → Ω) (w : σ → L) (t : Ω) :
    (MvPolynomial.aeval (fun a => Polynomial.C (z a) + Polynomial.C (algebraMap L Ω (w a)) * Polynomial.X)
        H).eval t = MvPolynomial.aeval (fun a => z a + t * algebraMap L Ω (w a)) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, hp, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    ring

theorem aeval_translate_invariant (H : MvPolynomial σ L) (w : σ → L)
    (hw : ∀ s : L, MvPolynomial.aeval (fun a => MvPolynomial.X a + MvPolynomial.C (s * w a)) H = H)
    (z : σ → Ω) (t : Ω) :
    MvPolynomial.aeval (fun a => z a + t * algebraMap L Ω (w a)) H = MvPolynomial.aeval z H := by
  set p := MvPolynomial.aeval
    (fun a => Polynomial.C (z a) + Polynomial.C (algebraMap L Ω (w a)) * Polynomial.X) H with hp
  have scaled_root_bound : ∀ s : L, (p - Polynomial.C (MvPolynomial.aeval z H)).IsRoot (algebraMap L Ω s) := by
    intro s
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, hp, eval_affine_line, sub_eq_zero]
    conv_rhs => rw [← hw s]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
    congr 1
    funext a
    simp
  have h0 : p - Polynomial.C (MvPolynomial.aeval z H) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (algebraMap L Ω).injective)
    rintro _ ⟨s, rfl⟩
    exact scaled_root_bound s
  have := congrArg (Polynomial.eval t) h0
  rwa [Polynomial.eval_sub, Polynomial.eval_C, hp, eval_affine_line, Polynomial.eval_zero, sub_eq_zero] at this

theorem translation_invariant_of_mem_span {n : ℕ} (hn : 0 < n) (W : Submodule L (σ → L)) (H : MvPolynomial σ L)
    (hH : H.IsHomogeneous n)
    (hinv : ∀ w ∈ W, MvPolynomial.aeval (fun a => MvPolynomial.X a + MvPolynomial.C (w a)) H = H)
    {y : σ → Ω} (hy : y ∈ Submodule.span Ω ((fun w a => algebraMap L Ω (w a)) '' (W : Set (σ → L)))) :
    MvPolynomial.aeval y H = 0 := by
  have key : ∀ x ∈ Submodule.span Ω ((fun w a => algebraMap L Ω (w a)) '' (W : Set (σ → L))),
      ∀ (t : Ω) (z : σ → Ω), MvPolynomial.aeval (z + t • x) H = MvPolynomial.aeval z H := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      intro t z
      have e : z + t • (fun a => algebraMap L Ω (w a)) = fun a => z a + t * algebraMap L Ω (w a) := by
        funext a
        simp
      rw [e]
      exact aeval_translate_invariant H w (fun s => by simpa using hinv (s • w) (W.smul_mem s hw)) z t
    | zero => intro t z; simp
    | add x x' _ _ hx hx' => intro t z; rw [smul_add, ← add_assoc, hx', hx]
    | smul c x _ hx => intro t z; rw [smul_smul, hx]
  have h := key y hy 1 0
  rw [one_smul, zero_add] at h
  rw [h, MvPolynomial.aeval_zero, MvPolynomial.constantCoeff_eq, hH.coeff_eq_zero (by simpa using hn.ne),
    map_zero]

omit [CharZero L] in
theorem mem_of_scalar_extension_mem_span [Fintype σ] [DecidableEq σ] (W : Submodule L (σ → L)) (v : σ → L)
    (wed_100 : (fun a => algebraMap L Ω (v a)) ∈
      Submodule.span Ω ((fun w a => algebraMap L Ω (w a)) '' (W : Set (σ → L)))) : v ∈ W := by
  by_contra hnot
  obtain ⟨f, hfv, h_mem_1994⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  let ψ : (σ → Ω) →ₗ[Ω] Ω :=
    ∑ a, algebraMap L Ω (f fun b => if a = b then 1 else 0) • LinearMap.proj a
  have hψ : ∀ x : σ → L, ψ (fun a => algebraMap L Ω (x a)) = algebraMap L Ω (f x) := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    simp [ψ, Algebra.smul_def, mul_comm]
  have hle : Submodule.span Ω ((fun w a => algebraMap L Ω (w a)) '' (W : Set (σ → L))) ≤ LinearMap.ker ψ := by
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hψ]
    have hw' : f w ∈ W.map f := Submodule.mem_map_of_mem hw
    rw [h_mem_1994, Submodule.mem_bot] at hw'
    rw [hw', map_zero]
  have h := hle wed_100
  rw [LinearMap.mem_ker, hψ] at h
  exact hfv ((map_eq_zero_iff _ (algebraMap L Ω).injective).mp h)

end is_unramified_extension_1

section Invariance
variable {L : Type} [Field L] {g : ℕ}

theorem tower_pairing_criterion_add {G : MvPolynomial (Fin g) L} {a b : Fin g → L}
    (ha : w_arith.tower_pairing_criterion.invariant_under_translation G a) (hb : w_arith.tower_pairing_criterion.invariant_under_translation G b) :
    w_arith.tower_pairing_criterion.invariant_under_translation G (a + b) := by
  unfold w_arith.tower_pairing_criterion.invariant_under_translation at *
  calc MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C ((a + b) i)) G
      = MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (a i))
          (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (b i)) G) := by
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        congr 1
        congr 1
        funext i
        simp [add_assoc]
    _ = G := by rw [hb, ha]

end Invariance


theorem nat_cast_pow_smul_mem {L M J : Type} [Field L] [CharZero L] (S' : MultigradedRadiusFiltration (MvPolynomial J L) M)
    {α : M → ℤ} {ρ : ℝ} (m e : ℕ) {x : MvPolynomial J L} (hx : x ∈ S'.V α ρ) : ((m : L) ^ e) • x ∈ S'.V α ρ := by
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul L]
  exact nsmul_mem hx _

theorem polynomial_subspace_estimate (hD : det_mem_weighted_filtration) (hP : TaylorValuationEstimates) (hh : w_arith.tower_pairing_criterion.directional_pair_homogeneity)
    (hi : w_arith.tower_pairing_criterion.is_homogeneous_specialization) (hz : w_arith.tower_pairing_criterion.valuation_subring_polynomial_condition) (L : Type) [Field L] [CharZero L]
    (g : ℕ) (W : Submodule L (Fin g → L)) (n : ℕ) (ℋ : Finset (MvPolynomial (Fin g) L)) (v : Fin g → L)
    (hs : TranslationInvariantForms W n ℋ) (wed_100 : v ∉ W) :
    ∃ h_arg_3624, TranslationInvariantForms (W ⊔ Submodule.span L {v}) (n ^ 2) h_arg_3624 ∧
      ∀ (M J : Type) [Fintype J] (S : MultigradedRadiusFiltration L M) (wt : J → M → ℤ) (u : J → Fin g → L) (j : J)
        (α : M → ℤ) (ρ : ℝ), u j = v → (∀ H ∈ ℋ, S.Poly wt (map_of_equiv_add_smul u H) α ρ) →
          ∀ H ∈ h_arg_3624, S.Poly wt (map_of_equiv_add_smul u H) ((2 * n) • α + n ^ 2 • wt j) (2 * n * ρ) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨{1}, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H hH
      rw [Finset.mem_singleton.mp hH]
      exact MvPolynomial.isHomogeneous_one _ _
    · intro H hH w _
      rw [Finset.mem_singleton.mp hH, map_one]
    · intro y hy
      have := hy 1 (Finset.mem_singleton_self _)
      simp at this
    · intro M J _ S wt u j α ρ _ _ H hH β
      rw [Finset.mem_singleton.mp hH, map_of_equiv_add_smul, map_one, MvPolynomial.coeff_one]
      split_ifs with h
      · subst h
        simpa using S.one_mem
      · exact zero_mem _
  let transform_lift_condition_1 : Fin ℋ.card → MvPolynomial (Fin g) L := fun i => (ℋ.equivFin.symm i : MvPolynomial (Fin g) L)
  have h_loc_6203 : ∀ i, transform_lift_condition_1 i ∈ ℋ := fun i => (ℋ.equivFin.symm i).2
  have hsurj : ∀ H ∈ ℋ, ∃ i, transform_lift_condition_1 i = H := fun H hH => ⟨ℋ.equivFin ⟨H, hH⟩, by simp [transform_lift_condition_1]⟩
  have house_zero_2 : ∀ y : Fin g → AlgebraicClosure L,
      (∀ i, MvPolynomial.aeval y (transform_lift_condition_1 i) = 0) ↔ y ∈ w_arith.tower_pairing_criterion.scalar_extension_span (AlgebraicClosure L) W := by
    intro y
    refine ⟨fun h => hs.zeros y fun H hH => ?_, fun h i => ?_⟩
    · obtain ⟨i, rfl⟩ := hsurj H hH
      exact h i
    · exact translation_invariant_of_mem_span hn W (transform_lift_condition_1 i) (hs.homogeneous _ (h_loc_6203 i)) (hs.invariant _ (h_loc_6203 i)) h
  obtain ⟨i₁, hv₁⟩ : ∃ i, MvPolynomial.eval v (transform_lift_condition_1 i) ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    refine wed_100 (mem_of_scalar_extension_mem_span (Ω := AlgebraicClosure L) W v ((house_zero_2 _).mp fun i => ?_))
    have e : ∀ P : MvPolynomial (Fin g) L, MvPolynomial.aeval (fun a => algebraMap L (AlgebraicClosure L) (v a)) P
        = algebraMap L (AlgebraicClosure L) (MvPolynomial.eval v P) := by
      intro P
      induction P using MvPolynomial.induction_on <;> simp_all
    rw [e, hcon i, map_zero]
  let H₂ : Fin (n * ℋ.card) → MvPolynomial (Fin g) L := fun κ =>
    ∑ j : Fin ℋ.card, (((κ : ℕ) + 1 : ℕ) : L) ^ ((j : ℕ) + 1) • transform_lift_condition_1 j
  have hH₂ : ∀ κ, (H₂ κ).IsHomogeneous n := fun κ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
      rw [MvPolynomial.smul_eq_C_mul]
      exact (hs.homogeneous _ (h_loc_6203 j)).C_mul _
  have complex_function_pairing : ∀ κ, w_arith.tower_pairing_criterion.paired_polynomial_family n v (transform_lift_condition_1 i₁) transform_lift_condition_1 κ = w_arith.tower_pairing_criterion.directional_polynomial_pair n v (transform_lift_condition_1 i₁) (H₂ κ) :=
    fun κ => rfl
  refine ⟨Finset.univ.image (w_arith.tower_pairing_criterion.paired_polynomial_family n v (transform_lift_condition_1 i₁) transform_lift_condition_1), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro G hG
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    rw [complex_function_pairing, sq]
    exact hh L g n v _ _ (hs.homogeneous _ (h_loc_6203 i₁)) (hH₂ κ)
  · intro G hG w hw
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨w₀, hw₀, z, hz', rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz'
    have hinv := hi L g n v _ _ (hs.homogeneous _ (h_loc_6203 i₁)) (hH₂ κ)
    have ti₂ : w_arith.tower_pairing_criterion.invariant_under_translation (H₂ κ) w₀ := by
      unfold w_arith.tower_pairing_criterion.invariant_under_translation
      simp only [H₂, map_sum, map_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [hs.invariant _ (h_loc_6203 j) w₀ hw₀]
    rw [complex_function_pairing]
    exact tower_pairing_criterion_add (hinv.2 w₀ (hs.invariant _ (h_loc_6203 i₁) w₀ hw₀) ti₂) (hinv.1 c)
  · intro y hy
    exact (hz L (AlgebraicClosure L) g n ℋ.card transform_lift_condition_1 W v i₁ (fun j => hs.homogeneous _ (h_loc_6203 j)) house_zero_2 hv₁ y).mp
      fun κ => hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ κ))
  · intro M J _ S wt u j α ρ hu log_height_le_of_size_bound G hG
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨S', hS'⟩ := hP L M S J wt
    have h₁ := poly_single_variable_substitution S wt S' hS' j (log_height_le_of_size_bound _ (h_loc_6203 i₁))
    have h₂ : weighted_coefficient_condition_1 S' (wt j) (single_variable_substitution j (map_of_equiv_add_smul u (H₂ κ))) α ρ := by
      refine poly_single_variable_substitution S wt S' hS' j ((hS' _ _ _).mp ?_)
      simp only [H₂, map_of_equiv_add_smul, map_sum, map_smul]
      exact Submodule.sum_mem _ fun i _ => nat_cast_pow_smul_mem S' _ _ ((hS' _ _ _).mpr (log_height_le_of_size_bound _ (h_loc_6203 i)))
    have hres := coeff_mul_mem S' (wt j) hD n h₁ h₂
    rw [← single_variable_substitution_shift_pair u v j hu, ← complex_function_pairing] at hres
    exact (hS' _ _ _).mp hres

section Transport
variable {L : Type} [Field L] {A B : Type}

theorem map_add_smul_rename {J : Type} [Fintype J] (u : J → B → L) (f : A → B) (H : MvPolynomial A L) :
    map_of_equiv_add_smul u (MvPolynomial.rename f H) = map_of_equiv_add_smul (fun j => u j ∘ f) H := by
  rw [map_of_equiv_add_smul, map_of_equiv_add_smul, MvPolynomial.aeval_rename]
  rfl

theorem translation_invariant_forms_rename [DecidableEq (MvPolynomial B L)] {W : Submodule L (A → L)} {n : ℕ}
    {ℋ : Finset (MvPolynomial A L)} (e : A ≃ B) (hs : TranslationInvariantForms W n ℋ) :
    TranslationInvariantForms (W.map (LinearMap.funLeft L L e.symm)) n (ℋ.image (MvPolynomial.rename e)) where
  homogeneous := by
    intro G hG
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hG
    exact (hs.homogeneous H hH).rename_isHomogeneous
  invariant := by
    intro G hG w' hw'
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hw'
    have h := congrArg (MvPolynomial.rename e) (hs.invariant H hH w hw)
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval] at h
    rw [MvPolynomial.aeval_rename]
    convert h using 3
    funext a
    simp
  zeros := by
    intro y hy
    have hy' : y ∘ e ∈ Submodule.span (AlgebraicClosure L)
        ((fun w a => algebraMap L (AlgebraicClosure L) (w a)) '' (W : Set (A → L))) := by
      apply hs.zeros
      intro H hH
      rw [← MvPolynomial.aeval_rename]
      exact hy _ (Finset.mem_image_of_mem _ hH)
    have is_unit_of_matrix_base_change := Submodule.mem_map_of_mem
      (f := LinearMap.funLeft (AlgebraicClosure L) (AlgebraicClosure L) e.symm) hy'
    rw [Submodule.map_span] at is_unit_of_matrix_base_change
    convert Submodule.span_mono ?_ is_unit_of_matrix_base_change using 1
    · funext b
      simp
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨LinearMap.funLeft L L e.symm w, Submodule.mem_map_of_mem hw, by funext b; simp⟩

end Transport

end polynomial_growth_transfer

theorem polynomial_growth_transfer_of_valuation (hh : w_arith.tower_pairing_criterion.directional_pair_homogeneity) (hi : w_arith.tower_pairing_criterion.is_homogeneous_specialization)
    (hz : w_arith.tower_pairing_criterion.valuation_subring_polynomial_condition) : polynomial_growth_transfer := by
  intro hD hP L A _ _ _ W n ℋ v hs wed_100
  classical
  let e := Fintype.equivFin A
  let φ : (A → L) →ₗ[L] (Fin (Fintype.card A) → L) := LinearMap.funLeft L L e.symm
  have h_loc_2569 : φ v ∉ W.map φ := by
    rintro ⟨w, hw, hwv⟩
    have h_loc_15264 : w = v := funext fun a => by simpa [φ] using congrFun hwv (e a)
    exact wed_100 (h_loc_15264 ▸ hw)
  obtain ⟨h_arg_4150, hsF, h_arg_9287⟩ := polynomial_growth_transfer.polynomial_subspace_estimate hD hP hh hi hz L _ (W.map φ) n
    (ℋ.image (MvPolynomial.rename e)) (φ v) (polynomial_growth_transfer.translation_invariant_forms_rename e hs) h_loc_2569
  refine ⟨h_arg_4150.image (MvPolynomial.rename e.symm), ?_, ?_⟩
  · have hcomp : (LinearMap.funLeft L L e.symm.symm).comp φ = LinearMap.id :=
      LinearMap.ext fun x => funext fun a => by simp [φ]
    have hW : (W.map φ ⊔ Submodule.span L {φ v}).map (LinearMap.funLeft L L e.symm.symm) =
        W ⊔ Submodule.span L {v} := by
      rw [Submodule.map_sup, ← Submodule.map_comp, hcomp, Submodule.map_id, Submodule.map_span,
        Set.image_singleton, ← LinearMap.comp_apply, hcomp, LinearMap.id_apply]
    rw [← hW]
    exact polynomial_growth_transfer.translation_invariant_forms_rename e.symm hsF
  · intro M J _ S wt u j α ρ hu log_height_le_of_size_bound G hG
    obtain ⟨root_coordinate_subspace, h_loc_23403, rfl⟩ := Finset.mem_image.mp hG
    rw [polynomial_growth_transfer.map_add_smul_rename]
    refine h_arg_9287 M J S wt (fun j => u j ∘ e.symm) j α ρ (by rw [hu]; rfl) ?_ root_coordinate_subspace h_loc_23403
    intro H hH
    obtain ⟨H₀, h_loc_107, rfl⟩ := Finset.mem_image.mp hH
    rw [polynomial_growth_transfer.map_add_smul_rename]
    convert log_height_le_of_size_bound H₀ h_loc_107 using 3
    funext a
    simp

end Corollaries_1.Curves_1
