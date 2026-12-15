module
public import P.ExistsEquivariantPolarization_M47607
public import P.DiagonalCoordinateOfCommonZero_M65290
public import P.SmoothChartTransition_M87037
public import P.EventuallyExistsHomogeneousPolynomial_M80367

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AdditiveGroupFunctorLift
variable {T : PolynomialGroupFunctor ρ} {t : ℕ} {E : AdditiveGroupFunctorLift T t}

theorem AffineChartSections.affine_chart_sections_of_smooth_coordinates (hF : prime_ring_polynomial_factorization_condition) (hρ : Homogeneous_1 ρ) (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) (D : E.AffineChartSections) :
    E.polynomial_order_condition_5 := by
  classical
  obtain ⟨n, ρ', h_loc_17569, hV, hC⟩ := D.exists_specialization_equations hρ hT
  let G := D.group hT hV hC
  obtain ⟨o, e, h0⟩ := G.cover (0 : E.WittCoordinateLift k)
  obtain ⟨-, M, cF, hhom, h_loc_1568, h_loc_6271⟩ := hF k (polynomial_order_bound_1 r t) (Fin n) ρ' G o e h0
  have hinv : ∀ a l, ∃ (P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (κ : Fin t → k),
      D.indexed_coordinate_polynomial_6 cF a l P κ := fun a l => D.exists_equivariant_polarization hT hV hC h0 h_loc_6271 a l
  choose P κ h_loc_13537 using hinv
  choose D₀ h_loc_8654 using fun (a c : Fin (polynomial_order_bound_1 r t + 1)) (m : Fin (r + 1)) =>
    eventually_exists_homogeneous_polynomial (k := k) c (fun m => exists_geometric_bound_of_generators r t (index r t c).1 m (index r t c).2.2)
      (P a (index r t c).2.1 m)
  let d := Finset.univ.sup fun p : Fin (polynomial_order_bound_1 r t + 1) × Fin (polynomial_order_bound_1 r t + 1) × Fin (r + 1) =>
    D₀ p.1 p.2.1 p.2.2
  have hd : ∀ a c m, D₀ a c m ≤ d := fun a c m =>
    Finset.le_sup (f := fun p : Fin (polynomial_order_bound_1 r t + 1) × Fin (polynomial_order_bound_1 r t + 1) × Fin (r + 1) =>
      D₀ p.1 p.2.1 p.2.2) (Finset.mem_univ (a, c, m))
  choose bounded_field_representation h_le_5420 h_loc_22190 using fun a c m => h_loc_8654 a c m d (hd a c m)
  let h_loc_23326 : Fin (polynomial_order_bound_1 r t + 1) → Fin (polynomial_order_bound_1 r t + 1) → Fin (polynomial_order_bound_1 r t + 1) →
      MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k := fun a c l =>
    if admissible_order r t c then cF a c l * MvPolynomial.X c ^ (d + 1)
    else bounded_order_polynomial_family c d (bounded_field_representation a c) (κ a (index r t c).2.1) l * MvPolynomial.X c ^ M
  have h_loc_18213 : ∀ c : Fin (polynomial_order_bound_1 r t + 1), exists_geometric_bound_of_generators r t (index r t c).1 (index r t c).2.1 (index r t c).2.2 = c :=
    fun c => (index r t).symm_apply_apply c
  have h_loc_84 : ∀ l : Fin (r + 1), admissible_order r t (exists_geometric_bound_of_generators r t l l none) := fun l => by
    simp [admissible_order]
  have hint : ∀ {L : Type} [Field L] [Algebra k L] {x : Fin (polynomial_order_bound_1 r t + 1) → L},
      Interior_1 (index_neighborhood r t) x → ∃ b₀, x (exists_geometric_bound_of_generators r t b₀ b₀ none) ≠ 0 := by
    rintro L _ _ x ⟨c, hc, hx⟩
    obtain ⟨b₀, rfl⟩ := (diagonal_index_iff c).1 ((neighborhood_eq_empty_iff c).1 hc)
    exact ⟨b₀, hx⟩
  have eva_108 : ∀ {L : Type} [Field L] [Algebra k L] {x : Fin (polynomial_order_bound_1 r t + 1) → L}, (∀ i, aeval x (ρ' i) = 0) →
      Interior_1 (index_neighborhood r t) x → ∀ {c}, x c ≠ 0 → ∀ ε, x (exists_geometric_bound_of_generators r t (index r t c).2.1 (index r t c).2.1 ε) ≠ 0 := by
    intro L _ _ x hx hI c hc ε
    obtain ⟨b₀, hb₀⟩ := hint hI
    exact D.diagonal_coordinate_of_common_zero hT h_loc_17569 hC hx hb₀ hc ε
  have hvc : ∀ {L : Type} [Field L] [Algebra k L] (a c : Fin (polynomial_order_bound_1 r t + 1))
      (x y : Fin (polynomial_order_bound_1 r t + 1) → L), admissible_order r t c → x c ≠ 0 →
      logValue_1 (M + (d + 1)) (h_loc_23326 a c) (index_neighborhood r t c) c x y = logValue_1 M (cF a c) ∅ c x y := by
    intro L _ _ a c x y hc hxc
    rw [(neighborhood_eq_empty_iff c).2 hc, ← log_value_mul_coordinate_pow (cF a c) (d + 1) hxc]
    congr 1
    funext l
    simp only [h_loc_23326, if_pos hc]
  have h_ne_zero_17 : ∀ {L : Type} [Field L] [Algebra k L] (a c : Fin (polynomial_order_bound_1 r t + 1))
      (x y : Fin (polynomial_order_bound_1 r t + 1) → L), ¬ admissible_order r t c → x c ≠ 0 →
      logValue_1 (M + (d + 1)) (h_loc_23326 a c) (index_neighborhood r t c) c x y =
        logValue_1 (d + 1) (bounded_order_polynomial_family c d (bounded_field_representation a c) (κ a (index r t c).2.1)) (index_neighborhood r t c) c x y := by
    intro L _ _ a c x y hc hxc
    rw [← log_value_mul_coordinate_pow (bounded_order_polynomial_family c d (bounded_field_representation a c) (κ a (index r t c).2.1)) M hxc, add_comm M]
    congr 1
    funext l
    simp only [h_loc_23326, if_neg hc]
  have com_102 : ∀ {L : Type} [Field L] [Algebra k L] {x y : Fin (polynomial_order_bound_1 r t + 1) → L},
      w_arith.AmpleCotangent_1.Tangent_1 ρ' x y → Interior_1 (index_neighborhood r t) x → ∀ a c, x c ≠ 0 →
      logValue_1 (M + (d + 1)) (h_loc_23326 a c) (index_neighborhood r t c) c x y =
        logValue_1 M (cF a (exists_geometric_bound_of_generators r t (index r t c).2.1 (index r t c).2.1 none)) ∅
          (exists_geometric_bound_of_generators r t (index r t c).2.1 (index r t c).2.1 none) x y := by
    intro L _ _ x y hxy hI a c hxc
    by_cases hc : admissible_order r t c
    · have hcc : exists_geometric_bound_of_generators r t (index r t c).2.1 (index r t c).2.1 none = c := by
        obtain ⟨h1, h2⟩ := hc
        conv_rhs => rw [← h_loc_18213 c]
        rw [h1, h2]
      rw [hcc, hvc a c x y hc hxc]
    · have hx : ∀ i, aeval x (ρ' i) = 0 := fun i => (hxy.2 i).1
      have hc' : x (exists_geometric_bound_of_generators r t (index r t c).1 (index r t c).2.1 (index r t c).2.2) ≠ 0 := by rwa [h_loc_18213 c]
      rw [h_ne_zero_17 a c x y hc hxc, off_diagonal_evaluation hc d (bounded_field_representation a c) _ y hxc (eva_108 hx hI hxc none)
          (fun j => eva_108 hx hI hxc _),
        homogeneous_coordinate_system_of_coefficients D hT h_loc_17569 hC hhom h_loc_1568 (h_loc_13537 a (index r t c).2.1) hxy (eva_108 hx hI hxc none) hc', h_loc_18213 c]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [h_loc_22190 a c m L x hxc]
      beta_reduce
      field_simp
      ring
  refine ⟨polynomial_order_bound_1 r t, n, ρ', G, fun R _ _ => AddEquiv.refl _, o, e,
    ⟨M + (d + 1), polynomial_order_bound_1 r t + 1, h_loc_23326, index_neighborhood r t, ?_, ?_, ?_, ?_⟩, rfl, h_loc_17569, fun R S _ _ _ _ f P => rfl, h0,
    fun b => neighborhood_eq_empty_iff b, ?_⟩
  · intro a c l
    by_cases hc : admissible_order r t c
    · simp only [h_loc_23326, if_pos hc]
      exact (hhom a c l).mul (isHomogeneous_X_pow c (d + 1))
    · simp only [h_loc_23326, if_neg hc]
      rw [add_comm M]
      exact (coordinate_polynomial_homogeneous_succ c d (h_le_5420 a c) _ l).mul (isHomogeneous_X_pow c M)
  · intro L _ _ x hx hI c hxc l hl
    rcases diagonal_generator_formula hl with rfl | ⟨j, rfl⟩
    · exact eva_108 hx hI hxc none
    · exact eva_108 hx hI hxc _
  · intro L _ _ x hx hI a c hxc
    by_cases hc : admissible_order r t c
    · rw [hvc a c x x hc hxc]
      have h1 : ∑ l, aeval x (cF a c l) * x l = 0 := by simpa using congrArg (aeval x) (h_loc_1568 a c)
      simp [logValue_1, h1]
    · rw [h_ne_zero_17 a c x x hc hxc, off_diagonal_evaluation hc d (bounded_field_representation a c) _ x hxc (eva_108 hx hI hxc none)
        (fun j => eva_108 hx hI hxc _)]
      rw [Finset.sum_eq_zero (fun m _ => by rw [show ∀ u v : L, u * v - v * u = 0 from fun u v => by ring,
          zero_div, mul_zero]),
        Finset.sum_eq_zero (fun j _ => by rw [div_self (eva_108 hx hI hxc _), div_self (eva_108 hx hI hxc none), sub_self,
          mul_zero]), add_zero]
  · intro L _ _ x y hxy hI a b b' hb hb'
    have hx : ∀ i, aeval x (ρ' i) = 0 := fun i => (hxy.2 i).1
    rw [com_102 hxy hI a b hb, com_102 hxy hI a b' hb',
      ← polynomial_derivation_rank_condition.normalized_coordinate_sum (hhom a _) (h_loc_1568 a _) (eva_108 hx hI hb none),
      ← polynomial_derivation_rank_condition.normalized_coordinate_sum (hhom a _) (h_loc_1568 a _) (eva_108 hx hI hb' none)]
    exact PolynomialGroupFunctor.smooth_chart_transition G h_loc_17569 h_loc_6271 hxy (eva_108 hx hI hb none) (eva_108 hx hI hb' none) (h_loc_84 _) (h_loc_84 _) a
  · intro R _ _ b x y P Q hP hQ
    show G.EtaleSolution (P - Q) o fun a => TrivSqZeroExt.inl (algebraMap k R (e a)) +
      TrivSqZeroExt.inr (∑ l, aeval x (h_loc_23326 a b l) * y l)
    by_cases hb : admissible_order r t b
    · have hxb : x b = 1 := by simpa using congrArg TrivSqZeroExt.fst (G.etale_solution_reindex_iff hQ).1
      have h_loc_24996 : (fun a => TrivSqZeroExt.inl (algebraMap k R (e a)) +
          TrivSqZeroExt.inr (∑ l, aeval x (h_loc_23326 a b l) * y l) : Fin (polynomial_order_bound_1 r t + 1) → DualNumber R) =
          fun a => TrivSqZeroExt.inl (algebraMap k R (e a)) + TrivSqZeroExt.inr (∑ l, aeval x (cF a b l) * y l) :=
        funext fun a => by simp only [h_loc_23326, if_pos hb, map_mul, map_pow, aeval_X, hxb, one_pow, mul_one]
      rw [h_loc_24996]
      exact h_loc_6271 R b x y P Q hP hQ
    · by_cases hR : Subsingleton R
      · have : Subsingleton (DualNumber R) :=
          ⟨fun u v => TrivSqZeroExt.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
        have h := h_loc_6271 R b x y P Q hP hQ
        convert h using 1
      · rw [not_subsingleton_iff_nontrivial] at hR
        have : Nontrivial (DualNumber R) :=
          ⟨⟨0, 1, fun h => zero_ne_one (α := R) (by simpa using congrArg TrivSqZeroExt.fst h)⟩⟩
        exact absurd (G.smooth_coordinates_of_affine_open hQ) hb

end AdditiveGroupFunctorLift
end Corollaries_1.LogCotangent_1
