module
public import P.QuotOfSizeMono_M60196

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1.ArithmeticSpecialization_3
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel Corollaries_1.Curves_1 Finset

set_option maxHeartbeats 2000000 in
open Classical in
theorem period_matrix_bound_of_bombieri_lang (hbl : iterate_and_jump_growth_laws) (h_arg_7465 : bombieri_lang_height_conjecture_1) (h_loc_6259 : absolute_height_condition_2) {G G' : ℕ → ℕ}
    (blo_104 : theta_locus_at 1 G G') (hrep : chart_representation_and_extension_laws G) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : Med_100 F K} {P₀ : F[X][X]} {y : K} {g k : ℕ} {H₀ H : ℝ} {M : Type} [Fintype M] [DecidableEq M]
    (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (j : 𝓑.sta_100 ↪ M) (o : M) (a₀ a₁ : 𝓑.sta_100) (log_height_le_of_size_bound : Sized_1 𝓑 P₀ y g H₀)
    (h_loc_20275 : H₀ ≤ H) (hM : Fintype.card M ≤ g) (ho : o ∉ Set.range j) (ha : a₀ ≠ a₁) (hg2 : 2 ≤ g)
    (h_loc_107 : 0 ≤ H₀) (hH : 0 ≤ H) (h_le_7478 : g ≤ G^[99] g)
    {n₁ : ℕ} {Φ₁ : Fin n₁ → K} {h_arg_651 : Finset P.L} {B₁ : Set (poi_100 F K)} (hn₁ : n₁ + h_arg_651.card ≤ G^[99] g)
    (hΦ₁ : ∀ f, SubmoduleLimitModel F 𝓑.t y (G^[99] g) (G^[99] g * (1 + H₀)) (Φ₁ f))
    (h_arg_13806 : ∀ u ∈ h_arg_651, u ≠ 0 ∧ Quo_100 (G^[99] g) (fun p : M × Fin n₁ => P.x (.inr p.1) (Φ₁ p.2)) u)
    (hB₁ : B₁.encard ≤ G^[99] g)
    {n₂ : ℕ} {Φ₂ : Fin n₂ → K} {Λ : Finset K} {h_arg_438 : Finset P.L} {Sc : Finset F} {N : ℕ}
    {B₂ : Set (poi_100 F K)} (hn₂ : n₂ + h_arg_438.card ≤ G^[99] (g + k))
    (hΦ₂ : ∀ f, SubmoduleLimitModel F 𝓑.t y (G^[99] (g + k)) (G^[99] (g + k) * (1 + H)) (Φ₂ f)) (h_cont_85 : Λ.card ≤ G^[99] g)
    (h_arg_10553 : ∀ u ∈ h_arg_438, u ≠ 0 ∧ Quo_100 (G^[99] (g + k)) (fun p : M × Fin n₂ => P.x (.inr p.1) (Φ₂ p.2)) u)
    (h_arg_6617 : Sc.card ≤ G^[99] g) (h_arg_5929 : ∀ s ∈ Sc, s ≠ 0 ∧ ht s ≤ G^[99] g * (1 + H)) (lie_103 : 0 < N)
    (hN : N ≤ 2 ^ G^[99] (g + k)) (hB₂ : B₂.encard ≤ G^[99] g)
    {h_loc_11587 : Finset K} {S₀ : Finset F} {B₃ : Set (poi_100 F K)} (h_arg_13765 : h_loc_11587.card + S₀.card ≤ G^[99] g)
    (h_mem_2376 : ∀ u ∈ h_loc_11587, 𝓑.D u ≠ 0 ∧ SubmoduleLimitModel F 𝓑.t y (G^[99] g) (G^[99] g * (1 + H₀)) u)
    (h_loc_5334 : ∀ s ∈ S₀, s ≠ 0 ∧ ht s ≤ G^[99] g * (1 + H₀)) (h_loc_708 : B₃.encard ≤ G^[99] g)
    {h_arg_5302 : Finset K} {valuation_tuple_equivalent : Finset F} (h_arg_927 : h_arg_5302.card + valuation_tuple_equivalent.card ≤ G g)
    (h_arg_37 : ∀ u ∈ h_arg_5302, 𝓑.D u ≠ 0 ∧ SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H₀)) u)
    (h_loc_24510 : ∀ c ∈ valuation_tuple_equivalent, c ≠ 0 ∧ ht c ≤ G g * (1 + H₀))
    {h_arg_3819 : K → Set (poi_100 F K)} (h_arg_7867 : ∀ f ∈ Λ, (h_arg_3819 f).encard ≤ G (G^[99] g))
    {Ξ h_arg_3910 : M → Finset P.L} (hT : derivation_finset_family_compatibility (P.pd ∘ Sum.inr) Ξ) (hT' : derivation_finset_family_compatibility (P.pd ∘ Sum.inr) h_arg_3910)
    (hdiff : ∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ h_arg_3910 i)
    (h_loc_7724 Ψ : Finset K) (h_loc_20096 : h_loc_7724 = (h_loc_11587 ∪ insert 𝓑.t h_arg_5302) ∪ (h_loc_11587 ∪ insert 𝓑.t h_arg_5302).image 𝓑.D)
    (hΨ : Ψ = (Finset.univ.image 𝓑.s ∪ Finset.univ.image fun a => 𝓑.D (𝓑.s a)) ∪ h_loc_7724)
    (Φ : Fin (n₁ + n₂ + Ψ.card) → K) (h_le_1160 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.castAdd n₂ f)) = Φ₁ f)
    (h_loc_13548 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.natAdd n₁ f)) = Φ₂ f)
    (h_loc_17724 : ∀ f (hf : f ∈ Ψ), Φ (Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩)) = f)
    (h_le_1909 : ∀ f, Φ (Fin.natAdd (n₁ + n₂) f) = (Ψ.equivFin.symm f : K))
    (U 𝒰 : Finset P.L) (S : Finset F) (B : Set (poi_100 F K))
    (hU : U = ((Finset.univ ×ˢ h_loc_7724).image fun p : M × K => P.x (.inr p.1) p.2) ∪
      ((Finset.univ.filter fun p : M × M => p.1 ≠ p.2).image fun p =>
        P.x (.inr p.1) 𝓑.t - P.x (.inr p.2) 𝓑.t) ∪ {1, (Matrix.of fun b c => exi_110 P (.inr (j c)) b).det} ∪
      ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => tangent_minor_cross_identity P j o a₀ a₁ i) ∪
      ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i =>
        P.pd (.inr i) (tangent_minor_cross_identity P j o a₀ a₁ i)) ∪
      ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i) ∪
      ((Finset.univ ×ˢ Finset.univ.filter fun i => i ∉ Set.range j).image fun p : 𝓑.sta_100 × M =>
        dual_number_eval_1 P j p.1 p.2))
    (h𝒰 : 𝒰 = h_arg_651 ∪ h_arg_438 ∪ U) (hS : S = Sc ∪ valuation_tuple_equivalent ∪ S₀ ∪ {(N : F)})
    (hB : B = B₁ ∪ B₂ ∪ B₃ ∪ ⋃ f ∈ Λ, h_arg_3819 f) :
    n₁ + n₂ + Ψ.card + 𝒰.card + S.card ≤ G' (g + k) ∧
      (∀ f, SubmoduleLimitModel F 𝓑.t y (G' (g + k)) (G' (g + k) * (1 + H)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ Quo_100 (G' (g + k)) (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) u) ∧
      (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G' (g + k) * (1 + H)) ∧ B.encard ≤ G' g := by
  set h_loc_24292 : Finset K := insert 𝓑.t h_arg_5302 with h_arg_2111
  set dt : P.L := (Matrix.of fun b c => exi_110 P (.inr (j c)) b).det with hdt
  have h_ne_zero_241 : ∀ u ∈ h_loc_24292, 𝓑.D u ≠ 0 := fun u hu => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [𝓑.derivation_eq]; exact one_ne_zero
    · exact (h_arg_37 u hu).1
  obtain ⟨hTi, h_arg_12227, h_arg_3381, h_mem_1358, h_arg_3592, h2g, h_ne_zero_1243, h_arg_2213⟩ := iterate_growth_bounds_2 hbl blo_104 g k
  obtain ⟨hlt, -, -, -, h_arg_3746, -⟩ := hbl G blo_104.1
  have h_le_43 : G g ≤ G^[110] g := h_arg_12227 1 (by norm_num) g le_rfl
  have h_le_595 : G (G g) ≤ G^[110] g := h_arg_12227 2 (by norm_num) g le_rfl
  have h_le_4643 : G^[99] g ≤ G^[110] g := h_arg_12227 99 (by norm_num) g le_rfl
  have h_le_8850 : G (G^[99] g) ≤ G^[110] g := by
    have := h_arg_12227 100 (by norm_num) g le_rfl
    rwa [Function.iterate_succ_apply'] at this
  have h_le_28 : G^[99] (g + k) ≤ G^[110] (g + k) := hTi 99 (by norm_num) (g + k) le_rfl
  have h_le_6595 : g + 1 ≤ G^[110] g := by omega
  have pol_110 : 1 ≤ G^[110] (g + k) := by omega
  have h_le_8828 : 1 ≤ G^[110] g := by omega
  have h_loc_17465 : N ≤ G^[110] (g + k) := by
    have h2 : 2 ^ G^[99] (g + k) ≤ G^[99 + 1] (g + k) := (h_arg_3746 99 (g + k) _ _ le_rfl le_rfl).2.2.2.1
    exact hN.trans (h2.trans (hTi 100 (by norm_num) (g + k) le_rfl))
  have h_integrable_83 : Fintype.card 𝓑.sta_100 ≤ g := log_height_le_of_size_bound.card_le
  have hMg : Fintype.card M ≤ g := hM
  have h_lt_866 : g < 2 ^ g := by
    exact Nat.lt_two_pow_self
  have h_le_3810 : Fintype.card 𝓑.sta_100 + 10 ≤ G^[110] (g + k) := by
    have h1 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega
  have polynomial_relation_iff : G^[110] (g + k) ^ 2 ≤ G^[110] (g + k) ^ 10 := Nat.pow_le_pow_right pol_110 (by norm_num)
  have h_le_4992 : G^[110] (g + k) ≤ G^[110] (g + k) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h_le_5815 : G^[110] g ^ 2 ≤ G^[110] g ^ 10 := Nat.pow_le_pow_right h_le_8828 (by norm_num)
  have h_le_7187 : 2 * G^[110] (g + k) ^ 2 ≤ G' (g + k) := by linarith
  have h_le_20 : G^[110] (g + k) ≤ G' (g + k) := by linarith
  have h_le_160 : polynomial_complexity_bound_3 (Fintype.card 𝓑.sta_100) ≤ G' (g + k) := by
    have := Nat.pow_le_pow_left h_le_3810 10
    unfold polynomial_complexity_bound_3
    linarith
  have h_loc_8922 : (1 : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast pol_110
  have h_loc_13860 : ((G g : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_le_43.trans h_arg_3381
  have h_loc_3518 : ((G (G g) : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_le_595.trans h_arg_3381
  have h_loc_13242 : ((G^[99] g : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_le_4643.trans h_arg_3381
  have h_loc_16796 : ((G (G^[99] g) : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_le_8850.trans h_arg_3381
  have h_loc_19355 : ((G^[99] (g + k) : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_le_28
  have h_le_5516 : g ≤ G g := (hlt g).le
  have continuous_matrix_eq : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by have := hlt g; omega)
  have h_loc_11756 : (1 : ℝ) ≤ G^[99] g := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
  have h_le_4779 : H₀ ≤ G g * (1 + H₀) := by nlinarith
  have h_le_6458 : H₀ ≤ G^[99] g * (1 + H₀) := by nlinarith
  have h_loc_17562 := standard_monomial_model_bound hrep hlt log_height_le_of_size_bound hg2
  have h_mem_384 : ∀ f ∈ Ψ, SubmoduleLimitModel F 𝓑.t y (G' (g + k)) (G' (g + k) * (1 + H)) f := by
    intro f hf
    have up : ∀ {a : ℕ} {b : ℝ}, SubmoduleLimitModel F 𝓑.t y a b f → a ≤ G^[110] (g + k) →
        b ≤ G^[110] (g + k) * (1 + G^[110] (g + k) * (1 + H)) →
          SubmoduleLimitModel F 𝓑.t y (G' (g + k)) (G' (g + k) * (1 + H)) f :=
      fun h ha hb => submodule_limit_of_bounds h ha hb h_le_7187 hH
    simp only [hΨ, h_loc_20096, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ((hu | hu) | ⟨u, hu, rfl⟩)
    · exact up (h_loc_17562.2 a).1 (h_le_43.trans h_arg_3381)
        (mul_one_add_height_le (by positivity) h_loc_13860 h_loc_8922 h_loc_107 h_loc_20275)
    · exact up (h_loc_17562.2 a).2 (h_le_595.trans h_arg_3381)
        (nested_product_mono (by positivity) h_loc_3518 (by positivity) h_loc_13860 h_loc_107 h_loc_20275)
    · exact up (h_mem_2376 f hu).2 (h_le_4643.trans h_arg_3381)
        (mul_one_add_height_le (by positivity) h_loc_13242 h_loc_8922 h_loc_107 h_loc_20275)
    · rcases Finset.mem_insert.1 hu with rfl | hu
      · exact up h_loc_17562.1 (by omega)
          (le_trans (by linarith) (mul_one_add_height_le zero_le_one h_loc_8922 h_loc_8922 h_loc_107 h_loc_20275))
      · exact up (h_arg_37 f hu).2 (h_le_43.trans h_arg_3381)
          (mul_one_add_height_le (by positivity) h_loc_13860 h_loc_8922 h_loc_107 h_loc_20275)
    · rcases hu with hu | hu
      · exact up (enlarge_size_bound hrep log_height_le_of_size_bound h_le_7478 h_le_6458 (h_mem_2376 u hu).2).1 (h_le_8850.trans h_arg_3381)
          (nested_product_mono (by positivity) h_loc_16796 (by positivity) h_loc_13242 h_loc_107 h_loc_20275)
      · rcases Finset.mem_insert.1 hu with rfl | hu
        · exact up (enlarge_size_bound hrep log_height_le_of_size_bound le_rfl le_rfl h_loc_17562.1).1 (h_le_43.trans h_arg_3381)
            (mul_one_add_height_le (by positivity) h_loc_13860 h_loc_8922 h_loc_107 h_loc_20275)
        · exact up (enlarge_size_bound hrep log_height_le_of_size_bound h_le_5516 h_le_4779 (h_arg_37 u hu).2).1 (h_le_595.trans h_arg_3381)
            (nested_product_mono (by positivity) h_loc_3518 (by positivity) h_loc_13860 h_loc_107 h_loc_20275)
  have h_mem_1771 : ∀ b, 𝓑.s b ∈ Ψ := fun b => by
    rw [hΨ]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  have h_mem_1281 : ∀ b, 𝓑.D (𝓑.s b) ∈ Ψ := fun b => by
    rw [hΨ]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun a => 𝓑.D (𝓑.s a)) (Finset.mem_univ b)))
  have h_mem_1362 : ∀ f ∈ h_loc_7724, f ∈ Ψ := fun f hf => by
    rw [hΨ]
    exact Finset.mem_union_right _ hf
  have h_mem_32 : 𝓑.t ∈ Ψ := h_mem_1362 _ (by
    rw [h_loc_20096]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
  have h_ne_zero_908 : ∀ f ∈ h_loc_7724, f ≠ 0 := by
    intro f hf
    rw [h_loc_20096] at hf
    rcases Finset.mem_union.1 hf with hf | hf
    · intro h0
      rcases Finset.mem_union.1 hf with hf | hf
      · exact (h_mem_2376 f hf).1 (by rw [h0, map_zero])
      · exact h_ne_zero_241 f hf (by rw [h0, map_zero])
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hf
      rcases Finset.mem_union.1 hu with hu | hu
      · exact (h_mem_2376 u hu).1
      · exact h_ne_zero_241 u hu
  have hq : ∀ {u : P.L}, Quo_100 2 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) u →
      Quo_100 (G' (g + k)) (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) u :=
    fun h => quot_of_size_mono h_arg_7465 (by omega) _ h
  have h_loc_24596 : ∀ i f (hf : f ∈ Ψ),
      Quo_100 2 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) (P.x (.inr i) f) := by
    intro i f hf
    have h := (quot_of_size_pair h_arg_7465 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2))
      (i, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩)) (i, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩))).1
    simp only [h_loc_17724] at h
    exact h
  have hqt : ∀ i l, Quo_100 2 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2))
      (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) := by
    intro i l
    have h := (quot_of_size_pair h_arg_7465 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2))
      (i, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, h_mem_32⟩)) (l, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, h_mem_32⟩))).2.1
    simp only [h_loc_17724] at h
    exact h
  have h_le_4337 := h_loc_6259 F K log_height_le_of_size_bound.has_100 𝓑 M P j
  have h_loc_11289 : dt ≠ 0 := by
    intro h0
    have hinv : (Matrix.of fun b c => exi_110 P (.inr (j c)) b)⁻¹ = 0 :=
      Matrix.nonsing_inv_apply_not_isUnit _
        (by rw [show (Matrix.of fun b c => exi_110 P (.inr (j c)) b).det = 0 from h0]; exact not_isUnit_zero)
    apply h_le_4337.1 a₀ o ho
    simp only [dual_number_eval_1, complex_matrix_coefficient, hinv, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
  have h_loc_15803 := standard_monomial_bound_of_bombieri_lang h_arg_7465 P j o a₀ a₁ Φ
    (fun b => Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, h_mem_1771 b⟩))
    (fun b => Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, h_mem_1281 b⟩)) (fun b => h_loc_17724 _ _) (fun b => h_loc_17724 _ _) ho h_loc_11289
    h_le_4337.1
  have hnr : ∀ i, i ∉ insert o (Set.range j) → i ∉ Set.range j := fun i hi h => hi (Set.mem_insert_of_mem _ h)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    have h_le_3092 : h_loc_24292.card ≤ h_arg_5302.card + 1 := Finset.card_insert_le _ _
    have h_le_1099 : h_loc_7724.card ≤ 2 * (h_loc_11587.card + h_loc_24292.card) := by
      rw [h_loc_20096]
      have h1 := Finset.card_union_le h_loc_11587 h_loc_24292
      have h2 : ((h_loc_11587 ∪ h_loc_24292).image 𝓑.D).card ≤ (h_loc_11587 ∪ h_loc_24292).card := Finset.card_image_le
      have h3 := Finset.card_union_le (h_loc_11587 ∪ h_loc_24292) ((h_loc_11587 ∪ h_loc_24292).image 𝓑.D)
      omega
    have h_le_3072 : Ψ.card ≤ 2 * Fintype.card 𝓑.sta_100 + h_loc_7724.card := by
      rw [hΨ]
      have h1 : (Finset.univ.image 𝓑.s).card ≤ Fintype.card 𝓑.sta_100 :=
        Finset.card_image_le.trans (by rw [Finset.card_univ])
      have h2 : (Finset.univ.image fun a => 𝓑.D (𝓑.s a)).card ≤ Fintype.card 𝓑.sta_100 :=
        Finset.card_image_le.trans (by rw [Finset.card_univ])
      have h3 := Finset.card_union_le (Finset.univ.image 𝓑.s) (Finset.univ.image fun a => 𝓑.D (𝓑.s a))
      have h4 := Finset.card_union_le (Finset.univ.image 𝓑.s ∪ Finset.univ.image fun a => 𝓑.D (𝓑.s a)) h_loc_7724
      omega
    have hUc : U.card ≤ Fintype.card M * h_loc_7724.card + Fintype.card M * Fintype.card M + 2 +
        Fintype.card M + Fintype.card M + Fintype.card M + Fintype.card 𝓑.sta_100 * Fintype.card M := by
      have c1 : ((Finset.univ ×ˢ h_loc_7724).image fun p : M × K => P.x (.inr p.1) p.2).card ≤
          Fintype.card M * h_loc_7724.card :=
        Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_univ])
      have c2 : ((Finset.univ.filter fun p : M × M => p.1 ≠ p.2).image fun p =>
          P.x (.inr p.1) 𝓑.t - P.x (.inr p.2) 𝓑.t).card ≤ Fintype.card M * Fintype.card M :=
        Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
          (by rw [Finset.card_univ, Fintype.card_prod]))
      have curve_point_vanishing_of_fiber_hypotheses : ({1, dt} : Finset P.L).card ≤ 2 := Finset.card_le_two
      have integer_ring_criterion_of_saturation : ∀ φ : M → P.L,
          ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image φ).card ≤ Fintype.card M :=
        fun φ => Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]))
      have polynomial_reduction_of_finite_count : ((Finset.univ ×ˢ Finset.univ.filter fun i => i ∉ Set.range j).image
          fun p : 𝓑.sta_100 × M => dual_number_eval_1 P j p.1 p.2).card ≤ Fintype.card 𝓑.sta_100 * Fintype.card M :=
        Finset.card_image_le.trans (by
          rw [Finset.card_product, Finset.card_univ]
          exact Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])))
      rw [hU]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ polynomial_reduction_of_finite_count)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (integer_ring_criterion_of_saturation _))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (integer_ring_criterion_of_saturation _))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (integer_ring_criterion_of_saturation _))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ curve_point_vanishing_of_fiber_hypotheses)
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add c1 c2)
    have h_le_606 : 𝒰.card ≤ h_arg_651.card + h_arg_438.card + U.card := by
      rw [h𝒰]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hSc : S.card ≤ Sc.card + valuation_tuple_equivalent.card + S₀.card + 1 := by
      rw [hS]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_singleton _).le)
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h_loc_565 : Fintype.card M * h_loc_7724.card ≤ G^[110] (g + k) * (6 * G^[110] (g + k)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h_loc_10984 : Fintype.card M * Fintype.card M ≤ G^[110] (g + k) * G^[110] (g + k) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hIM : Fintype.card 𝓑.sta_100 * Fintype.card M ≤ G^[110] (g + k) * G^[110] (g + k) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : G^[110] (g + k) * G^[110] (g + k) = G^[110] (g + k) ^ 2 := (sq _).symm
    nlinarith
  ·
    intro f
    induction f using Fin.addCases with
    | left f₁₂ =>
      induction f₁₂ using Fin.addCases with
      | left f₁ =>
        rw [h_le_1160]
        exact submodule_limit_of_bounds (hΦ₁ f₁) (h_le_4643.trans h_arg_3381) (mul_one_add_height_le (by positivity) h_loc_13242 h_loc_8922 h_loc_107 h_loc_20275) h_le_7187 hH
      | right f₂ =>
        rw [h_loc_13548]
        exact submodule_limit_of_bounds (hΦ₂ f₂) h_le_28 (mul_one_add_height_le (by positivity) h_loc_19355 h_loc_8922 hH le_rfl) h_le_7187 hH
    | right f₃ =>
      have e : Φ (Fin.natAdd (n₁ + n₂) f₃) = (Ψ.equivFin.symm f₃ : K) := h_le_1909 f₃
      rw [e]
      exact h_mem_384 _ (Ψ.equivFin.symm f₃).2
  ·
    intro u hu
    rw [h𝒰] at hu
    rcases Finset.mem_union.1 hu with hu | hu
    · rcases Finset.mem_union.1 hu with hu | hu
      · refine ⟨(h_arg_13806 u hu).1, quot_of_size_mono h_arg_7465 (show G^[99] g ≤ G' (g + k) by omega) _
          (quotient_size_reindex h_arg_7465 _ _ (fun p => (p.1, Fin.castAdd Ψ.card (Fin.castAdd n₂ p.2)))
            (fun p => by simp only [h_le_1160]) (h_arg_13806 u hu).2)⟩
      · refine ⟨(h_arg_10553 u hu).1, quot_of_size_mono h_arg_7465 (show G^[99] (g + k) ≤ G' (g + k) by omega) _
          (quotient_size_reindex h_arg_7465 _ _ (fun p => (p.1, Fin.castAdd Ψ.card (Fin.natAdd n₁ p.2)))
            (fun p => by simp only [h_loc_13548]) (h_arg_10553 u hu).2)⟩
    · rw [hU] at hu
      have hqf := fun {v : P.L} (h : Quo_100 (polynomial_complexity_bound_3 (Fintype.card 𝓑.sta_100))
          (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) v) =>
        quot_of_size_mono h_arg_7465 h_le_160 _ h
      rcases Finset.mem_union.1 hu with hu | h7
      · rcases Finset.mem_union.1 hu with hu | abv_100
        · rcases Finset.mem_union.1 hu with hu | h5
          · rcases Finset.mem_union.1 hu with hu | h4
            · rcases Finset.mem_union.1 hu with hu | h3
              · rcases Finset.mem_union.1 hu with h1 | h2
                · obtain ⟨⟨i, f⟩, hp, rfl⟩ := Finset.mem_image.1 h1
                  have hf := (Finset.mem_product.1 hp).2
                  exact ⟨(map_ne_zero (P.x (.inr i))).2 (h_ne_zero_908 f hf), hq (h_loc_24596 i f (h_mem_1362 f hf))⟩
                · obtain ⟨⟨i, l⟩, hp, rfl⟩ := Finset.mem_image.1 h2
                  have intermediate_valuation_condition_holds_2 : i ≠ l := (Finset.mem_filter.1 hp).2
                  refine ⟨fun h0 => ?_, hq (hqt i l)⟩
                  have hmem := hdiff i l (Ne.symm intermediate_valuation_condition_holds_2)
                  rcases Finset.mem_union.1 hmem with hm | hm
                  · exact (hT.choose_spec.2 i _ hm).1 (by rw [h0, map_zero])
                  · exact (hT'.choose_spec.2 i _ hm).1 (by rw [h0, map_zero])
              · rcases Finset.mem_insert.1 h3 with rfl | h3
                · exact ⟨one_ne_zero, hq (quot_of_size_pair h_arg_7465 _ (o, Fin.natAdd (n₁ + n₂)
                    (Ψ.equivFin ⟨_, h_mem_32⟩)) (o, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, h_mem_32⟩))).2.2⟩
                · rw [Finset.mem_singleton.1 h3]
                  exact ⟨h_loc_11289, hqf h_loc_15803.1⟩
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h4
              have hi' := (Finset.mem_filter.1 hi).2
              refine ⟨?_, hqf (h_loc_15803.2.2 i hi').1⟩
              simp only [tangent_minor_cross_identity]
              exact div_ne_zero (div_ne_zero (h_le_4337.1 _ _ (hnr i hi')) (h_le_4337.1 _ _ ho))
                (div_ne_zero (h_le_4337.1 _ _ (hnr i hi')) (h_le_4337.1 _ _ ho))
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h5
            have hi' := (Finset.mem_filter.1 hi).2
            refine ⟨fun h0 => ?_, hqf (h_loc_15803.2.2 i hi').2.1⟩
            apply (h_le_4337.2 o ho a₀ a₁ ha i hi').1
            simp only [finsum_over_fiber_eq_base_add_ite, h0, zero_div]
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 abv_100
          have hi' := (Finset.mem_filter.1 hi).2
          exact ⟨(h_le_4337.2 o ho a₀ a₁ ha i hi').1, hqf (h_loc_15803.2.2 i hi').2.2⟩
      · obtain ⟨⟨a, i⟩, hp, rfl⟩ := Finset.mem_image.1 h7
        have hi' := (Finset.mem_filter.1 (Finset.mem_product.1 hp).2).2
        exact ⟨h_le_4337.1 a i hi', hqf (h_loc_15803.2.1 a i hi')⟩
  ·
    intro c hc
    rw [hS] at hc
    have h_loc_17257 : ((G^[110] (g + k) : ℕ) : ℝ) ≤ G' (g + k) := by exact_mod_cast h_le_20
    have h_loc_9798 : (1 : ℝ) ≤ 1 + H := by linarith
    rcases Finset.mem_union.1 hc with hc | hc
    · rcases Finset.mem_union.1 hc with hc | hc
      · rcases Finset.mem_union.1 hc with hc | hc
        · exact ⟨(h_arg_5929 c hc).1, (h_arg_5929 c hc).2.trans
            (mul_le_mul_of_nonneg_right (h_loc_13242.trans h_loc_17257) (by linarith))⟩
        · exact ⟨(h_loc_24510 c hc).1, (h_loc_24510 c hc).2.trans
            (mul_le_mul (h_loc_13860.trans h_loc_17257) (by linarith) (by linarith) (by positivity))⟩
      · exact ⟨(h_loc_5334 c hc).1, (h_loc_5334 c hc).2.trans
          (mul_le_mul (h_loc_13242.trans h_loc_17257) (by linarith) (by linarith) (by positivity))⟩
    · rw [Finset.mem_singleton.1 hc]
      refine ⟨Nat.cast_ne_zero.2 (by omega), (height_nat_cast_1 N).trans ?_⟩
      have log_size_le : (N : ℝ) ≤ G' (g + k) := by exact_mod_cast h_loc_17465.trans h_le_20
      have : (0 : ℝ) ≤ G' (g + k) := by positivity
      nlinarith
  ·
    have log_height_nat_cast_le_finrank_mul : G^[99] g + G^[99] g + G^[99] g + Λ.card * G (G^[99] g) ≤ G' g := by
      have hm : Λ.card * G (G^[99] g) ≤ G^[110] g * G^[110] g :=
        Nat.mul_le_mul (by omega) h_le_8850
      have hsq : G^[110] g * G^[110] g = G^[110] g ^ 2 := (sq _).symm
      have h_le_1200 : G^[110] g ≤ G^[110] g ^ 2 := Nat.le_self_pow (by norm_num) _
      nlinarith
    have hBe : B.encard ≤ ((G^[99] g + G^[99] g + G^[99] g + Λ.card * G (G^[99] g) : ℕ) : ℕ∞) := by
      rw [hB]
      push_cast
      refine (Set.encard_union_le _ _).trans (add_le_add ((Set.encard_union_le _ _).trans
        (add_le_add ((Set.encard_union_le _ _).trans (add_le_add hB₁ hB₂)) h_loc_708)) ?_)
      refine (Finset.set_encard_biUnion_le Λ h_arg_3819).trans ?_
      refine (Finset.sum_le_sum fun f hf => h_arg_7867 f hf).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    exact hBe.trans (by exact_mod_cast log_height_nat_cast_le_finrank_mul)

end Corollaries_1.Curves_1.ArithmeticSpecialization_3
