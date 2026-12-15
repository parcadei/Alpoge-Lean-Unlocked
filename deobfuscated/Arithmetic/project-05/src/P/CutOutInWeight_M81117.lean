module
public import P.ExistsEmbeddingTensorRetraction_M17216
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem aeval_smul_of_is_homogeneous {σ : Type} [Fintype σ] {R : Type} [CommRing R] [Algebra k R]
    {q : MvPolynomial σ k} {n : ℕ} (hq : q.IsHomogeneous n) (a : R) (z : σ → R) :
    aeval (fun l => a * z l) q = a ^ n * aeval z q := by
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hn : ∑ i, d i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hq (mem_support_iff.mp hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hn]
  ring

private def homogenize_at {σ τ : Type} (c : τ) (w : σ → τ) (p : MvPolynomial σ k) : MvPolynomial τ k :=
  ∑ n ∈ Finset.range (p.totalDegree + 1), X c ^ (p.totalDegree - n) * rename w (homogeneousComponent n p)

private theorem homogenize_at_is_homogeneous {σ τ : Type} (c : τ) (w : σ → τ) (p : MvPolynomial σ k) :
    (homogenize_at c w p).IsHomogeneous p.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun n hn => ?_
  have hn' : n ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have h := (isHomogeneous_X_pow (R := k) c (p.totalDegree - n)).mul
    ((homogeneousComponent_isHomogeneous n p).rename_isHomogeneous (f := w))
  rwa [Nat.sub_add_cancel hn'] at h

private theorem aeval_homogenize_at_1 {σ τ : Type} [Fintype σ] {R : Type} [CommRing R] [Algebra k R] (c : τ)
    (w : σ → τ) (p : MvPolynomial σ k) (y : τ → R) (a : R) (z : σ → R) (hw : ∀ l, y (w l) = a * z l)
    (hc : y c = a) : aeval y (homogenize_at c w p) = a ^ p.totalDegree * aeval z p := by
  have hz : aeval z p = ∑ n ∈ Finset.range (p.totalDegree + 1), aeval z (homogeneousComponent n p) := by
    conv_lhs => rw [← sum_homogeneousComponent p]
    rw [map_sum]
  rw [hz, Finset.mul_sum, homogenize_at, map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [map_mul, map_pow, aeval_X, hc, aeval_rename, show y ∘ w = fun l => a * z l from funext hw,
    aeval_smul_of_is_homogeneous (homogeneousComponent_isHomogeneous n p), ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hn']

private theorem relations_vanish_of_system_vanish (ρ : ι → MvPolynomial (Fin (r + 1)) k) :
    ∃ S : Finset (MvPolynomial (Fin (r + 1)) k), ↑S ⊆ Set.range ρ ∧
      ∀ (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R), (∀ q ∈ S, aeval x q = 0) →
        ∀ i, aeval x (ρ i) = 0 := by
  classical
  obtain ⟨S, hS, hlo_136⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range ρ)).1
    (IsNoetherian.noetherian (Submodule.span (MvPolynomial (Fin (r + 1)) k) (Set.range ρ)))
  refine ⟨S, hS, fun R _ _ x hx i => ?_⟩
  have hle : Submodule.span (MvPolynomial (Fin (r + 1)) k) (↑S : Set (MvPolynomial (Fin (r + 1)) k)) ≤
      RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) :=
    Submodule.span_le.2 fun q hq => hx q hq
  exact hle (hlo_136 ▸ Submodule.subset_span ⟨i, rfl⟩)

namespace AdditiveGroupFunctorLift
variable {T : PolynomialGroupFunctor ρ} {t : ℕ} {E : AdditiveGroupFunctorLift T t}

private def standard_monomial_polynomial_2 (k : Type) [Field k] {r t : ℕ} (c : sta_100 r t) : MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k :=
  X ((index r t).symm c)

private theorem retraction_index_symm (D : E.AffineChartSections) (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R]
    (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (b'' l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    D.exists_embedding_tensor_retraction b x u ((index r t).symm (b'', l, ε)) = x l * aeval x (D.H b b'' ε) * unit_or_inverse u ε := by
  simp [AffineChartSections.exists_embedding_tensor_retraction]

private theorem aeval_retraction_coordinate (D : E.AffineChartSections) (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R]
    (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (b'' l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    aeval (D.exists_embedding_tensor_retraction b x u) (standard_monomial_polynomial_2 k (b'', l, ε)) = x l * aeval x (D.H b b'' ε) * unit_or_inverse u ε := by
  simp [standard_monomial_polynomial_2, AffineChartSections.exists_embedding_tensor_retraction]

private theorem aeval_retraction_none (D : E.AffineChartSections) (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R]
    (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (b'' l : Fin (r + 1)) :
    aeval (D.exists_embedding_tensor_retraction b x u) (standard_monomial_polynomial_2 k (b'', l, none)) = x l * x b'' ^ D.N := by
  rw [aeval_retraction_coordinate, D.coefficient_none_eq_pow, map_pow, aeval_X, unit_or_inverse_none, mul_one]

private def row_column_coordinate_polynomial (k : Type) [Field k] {r t : ℕ} (b' : Fin (r + 1)) (j : Fin t) :
    MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k :=
  standard_monomial_polynomial_2 k (b', b', some (j, true)) * standard_monomial_polynomial_2 k (b', b', some (j, false)) - standard_monomial_polynomial_2 k (b', b', none) ^ 2

private def chart_section_polynomial (D : E.AffineChartSections) (b' b'' l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k :=
  standard_monomial_polynomial_2 k (b'', l, ε) * standard_monomial_polynomial_2 k (b', b', none) ^ ((D.H b' b'' ε).totalDegree + 1) -
    standard_monomial_polynomial_2 k (b', l, none) *
      homogenize_at ((index r t).symm (b', b', none)) (fun l' => (index r t).symm (b', l', none)) (D.H b' b'' ε) *
      standard_monomial_polynomial_2 k (b', b', ε)

private def expand_polynomial_indices (k : Type) [Field k] {r t : ℕ} (b : Fin (r + 1)) (q : MvPolynomial (Fin (r + 1)) k) :
    MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k :=
  rename (fun l => (index r t).symm (b, l, none)) q

private theorem exists_units_of_chart_relation (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) (D : E.AffineChartSections) {R : Type} [CommRing R]
    [Algebra k R] {b b' : Fin (r + 1)} {x : Fin (r + 1) → R} {v : R} (hb : x b = 1)
    (hx : ∀ i, aeval x (ρ i) = 0) (wed_100 : v * x b' = 1) :
    ∃ s : Fin t → Rˣ, (∀ b'' ε, aeval x (D.H b b'' ε) = x b' ^ D.N * aeval (v • x) (D.H b' b'' ε) * unit_or_inverse s ε) ∧
      ∀ ε, aeval (v • x) (D.H b' b' ε) = 1 := by
  obtain ⟨Q, hQ⟩ := T.exists_etale_solution (hT b) hb hx
  have hQ' := T.smul (hT b') hQ wed_100
  have h1 : E.proj (D.sec b R ⟨x, T.etale_solution_reindex_iff hQ⟩) = Q := T.ext (D.proj_sec_etale_solution b R _) hQ
  have h2 : E.proj (D.sec b' R ⟨v • x, T.etale_solution_reindex_iff hQ'⟩) = Q := T.ext (D.proj_sec_etale_solution b' R _) hQ'
  obtain ⟨w, hw⟩ := (E.exact (D.sec b R ⟨x, T.etale_solution_reindex_iff hQ⟩ - D.sec b' R ⟨v • x, T.etale_solution_reindex_iff hQ'⟩)).1
    (by rw [map_sub, h1, h2, sub_self])
  exact ⟨w.toMul, fun b'' ε => D.aeval_chart_transition b b' R Q x (v • x) hQ hQ' w.toMul hw.symm b'' ε,
    fun ε => D.etale_solution_spec b' R Q _ hQ' ε⟩

private theorem normalized_unit_coordinate_relation (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) (D : E.AffineChartSections) {R : Type} [CommRing R] [Algebra k R]
    {b b' : Fin (r + 1)} {x : Fin (r + 1) → R} (u : Fin t → Rˣ) {v : R} (j : Fin t) (hb : x b = 1)
    (hx : ∀ i, aeval x (ρ i) = 0) (wed_100 : v * x b' = 1) : aeval (D.exists_embedding_tensor_retraction b x u) (row_column_coordinate_polynomial k b' j) = 0 := by
  obtain ⟨s, hs, homogeneous_component_eq_self_1⟩ := exists_units_of_chart_relation hT D hb hx wed_100
  have hu : unit_or_inverse u (some (j, true)) * unit_or_inverse u (some (j, false)) = 1 := by simp [unit_or_inverse]
  have hs1 : unit_or_inverse s (some (j, true)) * unit_or_inverse s (some (j, false)) = 1 := by simp [unit_or_inverse]
  simp only [row_column_coordinate_polynomial, map_sub, map_mul, map_pow, aeval_retraction_none]
  simp only [aeval_retraction_coordinate, hs, homogeneous_component_eq_self_1]
  linear_combination ((x b' * x b' ^ D.N) ^ 2 * unit_or_inverse s (some (j, true)) * unit_or_inverse s (some (j, false))) * hu +
    (x b' * x b' ^ D.N) ^ 2 * hs1

private theorem normalized_neighbor_relation (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) (D : E.AffineChartSections) {R : Type} [CommRing R]
    [Algebra k R] {b b' : Fin (r + 1)} {x : Fin (r + 1) → R} (u : Fin t → Rˣ) {v : R} (b'' l : Fin (r + 1))
    (ε : Option (Fin t × Bool)) (hb : x b = 1) (hx : ∀ i, aeval x (ρ i) = 0) (wed_100 : v * x b' = 1) :
    aeval (D.exists_embedding_tensor_retraction b x u) (chart_section_polynomial D b' b'' l ε) = 0 := by
  obtain ⟨s, hs, homogeneous_component_eq_self_1⟩ := exists_units_of_chart_relation hT D hb hx wed_100
  have hh := aeval_homogenize_at_1 ((index r t).symm (b', b', none)) (fun l' => (index r t).symm (b', l', none))
    (D.H b' b'' ε) (D.exists_embedding_tensor_retraction b x u) (x b' * x b' ^ D.N) (v • x)
    (fun l' => by
      rw [retraction_index_symm, D.coefficient_none_eq_pow, map_pow, aeval_X, unit_or_inverse_none, mul_one, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(x l' * x b' ^ D.N)) * wed_100)
    (by rw [retraction_index_symm, D.coefficient_none_eq_pow, map_pow, aeval_X, unit_or_inverse_none, mul_one])
  simp only [chart_section_polynomial, map_sub, map_mul, map_pow, aeval_retraction_none, hh]
  simp only [aeval_retraction_coordinate, hs, homogeneous_component_eq_self_1]
  ring

private theorem aeval_embedding_retraction (D : E.AffineChartSections) (b : Fin (r + 1)) {R S : Type} [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (x : Fin (r + 1) → R) (u : Fin t → Rˣ)
    (p : MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k) :
    aeval (D.exists_embedding_tensor_retraction b (fun l => f (x l)) fun j => Units.map (f : R →* S) (u j)) p =
      f (aeval (D.exists_embedding_tensor_retraction b x u) p) := by
  have hc : (D.exists_embedding_tensor_retraction b (fun l => f (x l)) fun j => Units.map (f : R →* S) (u j)) =
      fun c => f (D.exists_embedding_tensor_retraction b x u c) := by
    funext c
    have hH : ∀ q : MvPolynomial (Fin (r + 1)) k, aeval (fun l => f (x l)) q = f (aeval x q) := fun q =>
      (AlgHom.congr_fun (comp_aeval x f) q).symm
    have hU : ∀ ε, unit_or_inverse (fun j => Units.map (f : R →* S) (u j)) ε = f (unit_or_inverse u ε) := by
      rintro (_ | ⟨j, _ | _⟩) <;> simp [unit_or_inverse]
    simp only [AffineChartSections.exists_embedding_tensor_retraction, hH, hU, map_mul]
  rw [hc]
  exact (AlgHom.congr_fun (comp_aeval (D.exists_embedding_tensor_retraction b x u) f) p).symm

private theorem normalized_chart_relations (D : E.AffineChartSections) (b b' : Fin (r + 1))
    (p : MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k)
    (hp : ∀ (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (v : R), x b = 1 →
      (∀ i, aeval x (ρ i) = 0) → v * x b' = 1 → aeval (D.exists_embedding_tensor_retraction b x u) p = 0) :
    ∃ M : ℕ, ∀ (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R) (u : Fin t → Rˣ), x b = 1 →
      (∀ i, aeval x (ρ i) = 0) → x b' ^ M * aeval (D.exists_embedding_tensor_retraction b x u) p = 0 := by
  classical
  let G : Set (MvPolynomial (Fin (r + 1) ⊕ (Fin t × Bool)) k) := Set.range (fun i => rename Sum.inl (ρ i)) ∪
    Set.range (fun j : Fin t => X (Sum.inr (j, true)) * X (Sum.inr (j, false)) - 1)
  let J : Ideal (MvPolynomial (Fin (r + 1) ⊕ (Fin t × Bool)) k) := Ideal.span (insert (X (Sum.inl b) - 1) G)
  let A := MvPolynomial (Fin (r + 1) ⊕ (Fin t × Bool)) k ⧸ J
  have hG : ∀ q ∈ G, Ideal.Quotient.mk J q = 0 := fun q hq =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_insert_of_mem _ hq))
  have uniform_intermediate_valuation_condition_1 : ∀ q, aeval (fun s => Ideal.Quotient.mk J (X s)) q = Ideal.Quotient.mk J q := fun q => by
    have h := AlgHom.congr_fun (comp_aeval (R := k) (X : _ → MvPolynomial (Fin (r + 1) ⊕ (Fin t × Bool)) k)
      (Ideal.Quotient.mkₐ k J)) q
    rw [AlgHom.comp_apply, aeval_X_left_apply] at h
    simpa [Ideal.Quotient.mkₐ_eq_mk] using h.symm
  let xA : Fin (r + 1) → A := fun l => Ideal.Quotient.mk J (X (Sum.inl l))
  have hinv : ∀ j : Fin t,
      Ideal.Quotient.mk J (X (Sum.inr (j, true))) * Ideal.Quotient.mk J (X (Sum.inr (j, false))) = 1 := fun j => by
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub]
    exact hG _ (Or.inr ⟨j, rfl⟩)
  let eval_det_mul_det_mem : Fin t → Aˣ := fun j => ⟨_, _, hinv j, by rw [mul_comm]; exact hinv j⟩
  have hxb : xA b = 1 := by
    show Ideal.Quotient.mk J (X (Sum.inl b)) = 1
    rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have h_lt_1343 : ∀ i, aeval xA (ρ i) = 0 := fun i => by
    have h : aeval xA (ρ i) = Ideal.Quotient.mk J (rename Sum.inl (ρ i)) := by
      rw [← uniform_intermediate_valuation_condition_1, aeval_rename]; rfl
    rw [h]
    exact hG _ (Or.inl ⟨i, rfl⟩)
  let L := Localization.Away (xA b')
  let g : A →ₐ[k] L := IsScalarTower.toAlgHom k A L
  have hgx : ∀ q, aeval (fun l => g (xA l)) q = g (aeval xA q) := fun q =>
    (AlgHom.congr_fun (comp_aeval xA g) q).symm
  have hL := hp L (fun l => g (xA l)) (fun j => Units.map (g : A →* L) (eval_det_mul_det_mem j)) (IsLocalization.Away.invSelf (xA b'))
    (by show g (xA b) = 1; rw [hxb, map_one]) (fun i => by rw [hgx, h_lt_1343, map_zero])
    (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf (S := L) (xA b'))
  rw [aeval_embedding_retraction] at hL
  have hL' : algebraMap A L (aeval (D.exists_embedding_tensor_retraction b xA eval_det_mul_det_mem) p) = 0 := hL
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (xA b')) L _).1 hL'
  have hn' : xA b' ^ n * aeval (D.exists_embedding_tensor_retraction b xA eval_det_mul_det_mem) p = 0 := hn
  refine ⟨n, fun R _ _ x u hb hx => ?_⟩
  let e : Fin (r + 1) ⊕ (Fin t × Bool) → R :=
    Sum.elim x fun analytic_bound_of_sum => if analytic_bound_of_sum.2 then (u analytic_bound_of_sum.1 : R) else ((u analytic_bound_of_sum.1)⁻¹ : Rˣ)
  have exists_det_difference_representation : J ≤ RingHom.ker (aeval e : MvPolynomial (Fin (r + 1) ⊕ (Fin t × Bool)) k →ₐ[k] R) := by
    rw [Ideal.span_le]
    rintro q (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩)
    · simp [e, hb]
    · simp [e, aeval_rename, hx]
    · simp [e]
  let φ : A →ₐ[k] R := Ideal.Quotient.liftₐ J (aeval e) fun q hq => exists_det_difference_representation hq
  have hφ : ∀ q, φ (Ideal.Quotient.mk J q) = aeval e q := fun q => rfl
  have h_loc_20884 : ∀ l, φ (xA l) = x l := fun l => by
    show φ (Ideal.Quotient.mk J (X (Sum.inl l))) = x l
    rw [hφ, aeval_X]
    rfl
  have hx' : (fun l => φ (xA l)) = x := funext h_loc_20884
  have hu' : (fun j => Units.map (φ : A →* R) (eval_det_mul_det_mem j)) = u := funext fun j => Units.ext (by
    show φ (Ideal.Quotient.mk J (X (Sum.inr (j, true)))) = u j
    rw [hφ, aeval_X]
    rfl)
  have h := congrArg φ hn'
  rw [map_mul, map_pow, map_zero, ← aeval_embedding_retraction D b φ xA eval_det_mul_det_mem p, h_loc_20884 b', hx', hu'] at h
  exact h

private theorem chart_relations_over_comm_ring (D : E.AffineChartSections) (b' : Fin (r + 1))
    (G : MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k)
    (hG : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R) (u : Fin t → Rˣ)
      (v : R), x b = 1 → (∀ i, aeval x (ρ i) = 0) → v * x b' = 1 → aeval (D.exists_embedding_tensor_retraction b x u) G = 0) :
    ∃ m : ℕ, ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R) (u : Fin t → Rˣ),
      x b = 1 → (∀ i, aeval x (ρ i) = 0) → aeval (D.exists_embedding_tensor_retraction b x u) (standard_monomial_polynomial_2 k (b', b', none) ^ m * G) = 0 := by
  choose M hM using fun b => normalized_chart_relations D b b' G (hG b)
  refine ⟨∑ b, M b, fun b R _ _ x u hb hx => ?_⟩
  have hle : M b ≤ (D.N + 1) * ∑ b, M b :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [map_mul, map_pow, aeval_retraction_none, ← pow_succ', ← pow_mul, hd, pow_add, mul_comm (x b' ^ M b),
    mul_assoc, hM b R x u hb hx, mul_zero]

def AffineChartSections.witt_growth_condition (D : E.AffineChartSections) {n : ℕ} (ρ' : Fin n → MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (x : Fin (r + 1) → R) (u : Fin t → Rˣ), x b = 1 →
    (∀ i, aeval x (ρ i) = 0) → ∀ i, aeval (D.exists_embedding_tensor_retraction b x u) (ρ' i) = 0

def AffineChartSections.CutOutInWeight_1 (D : E.AffineChartSections) {n : ℕ} (ρ' : Fin n → MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (y : Fin (polynomial_order_bound_1 r t + 1) → R),
    y ((index r t).symm (b, b, none)) = 1 → (∀ i, aeval y (ρ' i) = 0) →
    ∃ (x : Fin (r + 1) → R) (u : Fin t → Rˣ), x b = 1 ∧ (∀ i, aeval x (ρ i) = 0) ∧ y = D.exists_embedding_tensor_retraction b x u

theorem AffineChartSections.exists_specialization_equations (hρ : Homogeneous_1 ρ) (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) (D : E.AffineChartSections) :
    ∃ (n : ℕ) (ρ' : Fin n → MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k), Homogeneous_1 ρ' ∧ D.witt_growth_condition ρ' ∧ D.CutOutInWeight_1 ρ' := by
  classical
  obtain ⟨S, h_arg_5523, hS⟩ := relations_vanish_of_system_vanish ρ
  choose mU h_le_297 using fun (b' : Fin (r + 1)) (j : Fin t) => chart_relations_over_comm_ring D b' (row_column_coordinate_polynomial k b' j)
    fun b R _ _ x u v hb hx wed_100 => normalized_unit_coordinate_relation hT D u j hb hx wed_100
  choose affine_combination_mem_target h_le_4108 using fun (b' : Fin (r + 1)) (c : sta_100 r t) =>
    chart_relations_over_comm_ring D b' (chart_section_polynomial D b' c.1 c.2.1 c.2.2)
      fun b R _ _ x u v hb hx wed_100 => normalized_neighbor_relation hT D u c.1 c.2.1 c.2.2 hb hx wed_100
  let φ : (Fin (r + 1) × S) ⊕ (Fin (r + 1) × Fin t) ⊕ (Fin (r + 1) × sta_100 r t) →
      MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k := fun f => match f with
    | .inl (b, q) => expand_polynomial_indices k b q.1
    | .inr (.inl (b', j)) => standard_monomial_polynomial_2 k (b', b', none) ^ mU b' j * row_column_coordinate_polynomial k b' j
    | .inr (.inr (b', c)) => standard_monomial_polynomial_2 k (b', b', none) ^ affine_combination_mem_target b' c * chart_section_polynomial D b' c.1 c.2.1 c.2.2
  have hX : ∀ c : sta_100 r t, (standard_monomial_polynomial_2 k c).IsHomogeneous 1 := fun c => isHomogeneous_X k _
  have hhom : ∀ f, ∃ e, (φ f).IsHomogeneous e := by
    rintro (⟨b, q, hq⟩ | ⟨b', j⟩ | ⟨b', c⟩)
    · obtain ⟨i, rfl⟩ := h_arg_5523 hq
      obtain ⟨e, he⟩ := hρ i
      exact ⟨e, he.rename_isHomogeneous⟩
    · have h2 : (standard_monomial_polynomial_2 k (b', b', none) ^ 2).IsHomogeneous (1 + 1) := (hX _).pow 2
      exact ⟨_, ((hX _).pow _).mul (((hX _).mul (hX _)).sub h2)⟩
    · have h1 := (hX (c.1, c.2.1, c.2.2)).mul ((hX (b', b', none)).pow ((D.H b' c.1 c.2.2).totalDegree + 1))
      have h2 := ((hX (b', c.2.1, none)).mul (homogenize_at_is_homogeneous ((index r t).symm (b', b', none))
        (fun l' => (index r t).symm (b', l', none)) (D.H b' c.1 c.2.2))).mul (hX (b', b', c.2.2))
      rw [show 1 + 1 * ((D.H b' c.1 c.2.2).totalDegree + 1) = 1 + (D.H b' c.1 c.2.2).totalDegree + 1 by ring] at h1
      exact ⟨_, ((hX _).pow _).mul (h1.sub h2)⟩
  have h_mem_816 : ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (x : Fin (r + 1) → R) (u : Fin t → Rˣ),
      x b = 1 → (∀ i, aeval x (ρ i) = 0) → ∀ f, aeval (D.exists_embedding_tensor_retraction b x u) (φ f) = 0 := by
    intro R _ _ b x u hb hx f
    rcases f with ⟨b', q, hq⟩ | ⟨b', j⟩ | ⟨b', c⟩
    · obtain ⟨i, rfl⟩ := h_arg_5523 hq
      obtain ⟨e, he⟩ := hρ i
      have h : (D.exists_embedding_tensor_retraction b x u ∘ fun l => (index r t).symm (b', l, none)) = fun l => x b' ^ D.N * x l :=
        funext fun l => by
          rw [Function.comp_apply, retraction_index_symm, D.coefficient_none_eq_pow, map_pow, aeval_X, unit_or_inverse_none, mul_one, mul_comm]
      show aeval (D.exists_embedding_tensor_retraction b x u) (expand_polynomial_indices k b' (ρ i)) = 0
      rw [expand_polynomial_indices, aeval_rename, h, aeval_smul_of_is_homogeneous he, hx i, mul_zero]
    · exact h_le_297 b' j b R x u hb hx
    · exact h_le_4108 b' c b R x u hb hx
  have h_loc_11894 : ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (y : Fin (polynomial_order_bound_1 r t + 1) → R),
      y ((index r t).symm (b, b, none)) = 1 → (∀ f, aeval y (φ f) = 0) →
      ∃ (x : Fin (r + 1) → R) (u : Fin t → Rˣ), x b = 1 ∧ (∀ i, aeval x (ρ i) = 0) ∧ y = D.exists_embedding_tensor_retraction b x u := by
    intro R _ _ b y hy h
    have hY : ∀ c, aeval y (standard_monomial_polynomial_2 k c) = y ((index r t).symm c) := fun c => aeval_X _ _
    let x : Fin (r + 1) → R := fun l => y ((index r t).symm (b, l, none))
    have hU : ∀ j, y ((index r t).symm (b, b, some (j, true))) * y ((index r t).symm (b, b, some (j, false))) = 1 :=
      fun j => by
        have h' := h (.inr (.inl (b, j)))
        simp only [φ, row_column_coordinate_polynomial, map_mul, map_sub, map_pow, hY, hy, one_pow, one_mul] at h'
        exact sub_eq_zero.1 h'
    let u : Fin t → Rˣ := fun j => ⟨_, _, hU j, by rw [mul_comm]; exact hU j⟩
    have hx : ∀ i, aeval x (ρ i) = 0 := hS R x fun q hq => by
      have h' := h (.inl (b, ⟨q, hq⟩))
      simp only [φ, expand_polynomial_indices, aeval_rename] at h'
      exact h'
    have hu : ∀ ε, y ((index r t).symm (b, b, ε)) = unit_or_inverse u ε := by
      rintro (_ | ⟨j, _ | _⟩)
      · rw [unit_or_inverse_none]; exact hy
      · rfl
      · rfl
    have key : ∀ b'' l ε, y ((index r t).symm (b'', l, ε)) =
        y ((index r t).symm (b, l, none)) * aeval x (D.H b b'' ε) * unit_or_inverse u ε := by
      intro b'' l ε
      have h' := h (.inr (.inr (b, (b'', l, ε))))
      have hh := aeval_homogenize_at_1 ((index r t).symm (b, b, none)) (fun l' => (index r t).symm (b, l', none))
        (D.H b b'' ε) y 1 x (fun l' => (one_mul _).symm) hy
      simp only [φ, chart_section_polynomial, map_mul, map_sub, map_pow, hY, hh, hu, unit_or_inverse_none, one_pow, one_mul,
        mul_one] at h'
      linear_combination h'
    refine ⟨x, u, hy, hx, funext fun c => ?_⟩
    have hc := key (index r t c).1 (index r t c).2.1 (index r t c).2.2
    simp only [Prod.mk.eta, Equiv.symm_apply_apply] at hc
    rw [hc]
    rfl
  let e := Fintype.equivFin ((Fin (r + 1) × S) ⊕ (Fin (r + 1) × Fin t) ⊕ (Fin (r + 1) × sta_100 r t))
  refine ⟨_, fun i => φ (e.symm i), fun i => hhom _, fun R _ _ b x u hb hx i => h_mem_816 R b x u hb hx _,
    fun R _ _ b y hy h => h_loc_11894 R b y hy fun f => ?_⟩
  simpa only [Equiv.symm_apply_apply] using h (e f)

end AdditiveGroupFunctorLift
end Corollaries_1.LogCotangent_1
