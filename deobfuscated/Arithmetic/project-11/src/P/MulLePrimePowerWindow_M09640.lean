import P.UniformSectionFrameBounds_M98243
import P.EffectiveFormBoundMono_M66836
import P.AlgOfSizeMono_M38744

section

noncomputable section
namespace ExplicitBounds_1.MultivariateArithmetic.exponential_integrability_inequality
open w_arith w_arith.V _root_.AbcStatement_1 MvPolynomial w_arith.V.EffectiveForm_1 MultivariateArithmetic.GrowthDualityHypotheses
open Fintype (card)

namespace intermediate_number_field_condition

def extend_with_single {ι R : Type} {r : ℕ} [DecidableEq ι] [AddCommMonoid R] (e : Fin r → ι) (l₀ : ι)
    (v : Fin r → R) (d : R) :
    ι → R :=
  Function.extend e v 0 + (Pi.single l₀ d : ι → R)

theorem map_extend_with_single {ι R S : Type} {r : ℕ} [DecidableEq ι] [CommRing R] [CommRing S] (φ : R →+* S)
    (e : Fin r → ι) (l₀ : ι) (v : Fin r → R) (d : R) (l : ι) :
    φ (extend_with_single e l₀ v d l) = extend_with_single e l₀ (φ ∘ v) (φ d) l := by
  unfold extend_with_single
  rw [Pi.add_apply, Pi.add_apply, map_add, Function.apply_extend φ]
  congr 1
  · congr 1
    funext x
    simp
  · by_cases h : l = l₀
    · subst h
      simp
    · simp [h]

theorem sum_mul_extend_with_single {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] {r : ℕ}
    {e : Fin r → ι}
    (he : Function.Injective e) (l₀ : ι) (v : Fin r → K) (d : K) (w : ι → K) :
    ∑ l, w l * extend_with_single e l₀ v d l = ∑ k, w (e k) * v k + w l₀ * d := by
  unfold extend_with_single
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · symm
    refine Fintype.sum_of_injective e he _ _ (fun l hl => ?_) (fun k => ?_)
    · simp [Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩)]
    · rw [he.extend_apply]
  · simp [Pi.single_apply]

theorem row_relation_of_span {μ ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (M : μ → ι → K) {r : ℕ}
    {f : Fin r → μ} {e : Fin r → ι} (he : Function.Injective e) (l₀ : ι)
    (hlo_136 : ∀ m, M m ∈ Submodule.span K (Set.range (M ∘ f))) (m : μ) :
    ∑ l, M m l * extend_with_single e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l = 0 := by
  set N : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => M (f i) (e j)
  set a := extend_with_single e l₀ (fun k => (N.updateCol k fun i => M (f i) l₀).det) (-N.det)
  let φ : (ι → K) →ₗ[K] K :=
    { toFun := fun w => ∑ l, w l * a l
      map_add' := fun w w' => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [mul_assoc, Finset.mul_sum] }
  have height_bihomogeneous_le : ∀ i, φ (M (f i)) = 0 := fun i => by
    change ∑ l, M (f i) l * a l = 0
    rw [sum_mul_extend_with_single he]
    have wed_100 : ∀ k, (N.updateCol k fun i => M (f i) l₀).det = N.cramer (fun i => M (f i) l₀) k :=
      fun k => (Matrix.cramer_apply _ _ k).symm
    have h : ∑ k, M (f i) (e k) * (N.cramer fun i => M (f i) l₀) k = N.det * M (f i) l₀ := by
      have h' := congrFun (Matrix.mulVec_cramer N fun i => M (f i) l₀) i
      simpa [Matrix.mulVec, dotProduct, N] using h'
    simp only [wed_100]
    rw [h]
    ring
  have hle : Submodule.span K (Set.range (M ∘ f)) ≤ LinearMap.ker φ :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ height_bihomogeneous_le i
  exact hle (hlo_136 m)

theorem injective_of_det_ne_zero {μ ι K : Type} [Field K] (M : μ → ι → K) {r : ℕ} {f : Fin r → μ}
    {e : Fin r → ι} (h : (Matrix.of fun i j => M (f i) (e j)).det ≠ 0) : Function.Injective e := by
  intro k k' h_le_515
  by_contra eva_108
  exact h (Matrix.det_zero_of_column_eq eva_108 fun i => by simp [h_le_515])

theorem exists_index_outside_pivots {μ ι K : Type} [Fintype ι] [Field K] (M : μ → ι → K) {r : ℕ}
    {f : Fin r → μ}
    {e : Fin r → ι} (h : (Matrix.of fun i j => M (f i) (e j)).det ≠ 0)
    (hme_100 : ∃ a : ι → K, a ≠ 0 ∧ ∀ m, ∑ l, M m l * a l = 0) : ∃ l₀, l₀ ∉ Set.range e := by
  obtain ⟨a, ha, hm⟩ := hme_100
  by_contra szp_100
  push Not at szp_100
  have he := injective_of_det_ne_zero M h
  have hmul : (Matrix.of fun i j => M (f i) (e j)).mulVec (a ∘ e) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply]
    rw [Fintype.sum_of_injective e he _ (fun l => M (f i) l * a l) (fun l hl => absurd (szp_100 l) hl)
      (fun k => rfl)]
    exact hm (f i)
  have hz := Matrix.eq_zero_of_mulVec_eq_zero h hmul
  exact ha (funext fun l => by
    obtain ⟨k, rfl⟩ := szp_100 l
    exact congrFun hz k)

theorem mul_le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) : g * (g + g) ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  rcases g with _ | g
  · simp
  · calc (g + 1) * (g + 1 + (g + 1)) ≤ (g + 1 + 2) * ((g + 1 + 2) * (g + 1 + 2)) :=
          Nat.mul_le_mul (by omega) (by nlinarith)
      _ = (g + 1 + 2) ^ 3 := by ring
      _ ≤ (g + 1 + 2) ^ (g + 1 + 2) := Nat.pow_le_pow_right (by omega) (by omega)

end intermediate_number_field_condition

open intermediate_number_field_condition in
theorem intermediate_number_field_1 : intermediate_number_field_condition := by
  intro G G' hL hQ g F π μ ι _ _ _ _ p A hι hA hme_100
  classical
  set M : μ → ι → F := fun m l => aeval p (A m l)
  obtain ⟨r, f, e, dif_105, hlo_136⟩ := GrowthDualityHypotheses.Pol_100.linear_system_solution_quot_size_bound.exi_129 M
  have he := injective_of_det_ne_zero M dif_105
  obtain ⟨l₀, hl₀⟩ := exists_index_outside_pivots M dif_105 hme_100
  set P : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ) := Matrix.of fun i j => A (f i) (e j)
  set Q : ι → MvPolynomial π ℤ :=
    extend_with_single e l₀ (fun k => (P.updateCol k fun i => A (f i) l₀).det) (-P.det)
  set φ : MvPolynomial π ℤ →+* F := (aeval p : MvPolynomial π ℤ →ₐ[ℤ] F).toRingHom
  have is_unit_of_matrix_base_change : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), φ N.det = (φ.mapMatrix N).det :=
    fun N => RingHom.map_det φ N
  have heval : ∀ l, φ (Q l) = extend_with_single e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l := by
    intro l
    rw [map_extend_with_single]
    congr 1
    · funext k
      simp only [Function.comp_apply, is_unit_of_matrix_base_change]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, P,
          Matrix.of_apply]
      split_ifs <;> rfl
    · rw [map_neg, is_unit_of_matrix_base_change]
      rfl
  have hr : r ≤ g := by simpa using (Fintype.card_le_of_injective e he).trans hι
  have hsize : r * (g + r) ≤ G g :=
    (Nat.mul_le_mul hr (Nat.add_le_add_left hr g)).trans (mul_le_prime_power_window hL.1 g)
  have noe_100 : ∀ l, Bounded_1 (G g) (Q l) := by
    intro l
    have h_loc_23027 : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), (∀ i j, Bounded_1 g (N i j)) →
        Bounded_1 (G g) N.det := fun N hN =>
      GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (by simpa using hsize) (GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_det_2 N hN)
    by_cases hl : l ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hl
      have eva_108 : e k ≠ l₀ := fun h => hl₀ ⟨k, h⟩
      simp only [Q, extend_with_single, Pi.add_apply, he.extend_apply, Pi.single_apply, eva_108, ↓reduceIte,
          add_zero]
      refine h_loc_23027 _ fun i j => ?_
      simp only [Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs
      · exact hA _ _
      · exact hA _ _
    · simp only [Q, extend_with_single, Pi.add_apply,
        Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩), Pi.zero_apply, zero_add]
      by_cases h : l = l₀
      · subst h
        simp only [Pi.single_eq_same]
        exact GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_neg (h_loc_23027 _ fun i j => hA _ _)
      · simp only [Pi.single_apply, h, ↓reduceIte]
        exact GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_zero_1 _
  refine ⟨fun l => φ (Q l), ?_, fun l => ?_, fun m => ?_⟩
  · intro h0
    have h := congrFun h0 l₀
    rw [heval] at h
    simp only [extend_with_single, Pi.add_apply, Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl₀ ⟨k, hk⟩),
      Pi.zero_apply, Pi.single_eq_same, zero_add, neg_eq_zero] at h
    exact dif_105 h
  · have hq : Quo_100 (G g) p (φ (Q l)) :=
      ⟨Q l, 1, noe_100 l, by simpa using GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_int_const (σ := π) (g := G g) (m := 1)
                               (by simpa using Nat.one_le_two_pow),
        by simp, by simp [φ]⟩
    have h1 := hQ (G g) F π p _ hq
    have hpos : 0 ≤ 1 + ∑ k, ht (p k) := by
      have : ∀ k, 0 ≤ ht (p k) := fun k =>
          div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => this k]
    have h_le_5658 : G (G g) ≤ G' g := by
      have h3 := GrowthDualityHypotheses.Pol_100.linear_system_solution_quot_size_bound.triple_apply_le_iterate hL.1 g
      have hmono : G (G g) ≤ G (G (G g)) := hL.1.1 (GrowthDualityHypotheses.Pol_100.linear_system_solution_quot_size_bound.lem_100 hL.1 _)
      exact (hmono.trans h3).trans (hL.2 g)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hpos)
    exact_mod_cast h_le_5658
  · have h := row_relation_of_span M he l₀ hlo_136 m
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    change M m l * φ (Q l) = _
    rw [heval]

end ExplicitBounds_1.MultivariateArithmetic.exponential_integrability_inequality
