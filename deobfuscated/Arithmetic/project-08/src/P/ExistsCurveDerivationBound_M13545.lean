module
public import P.WeightEqSumCoordinates_M22206

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 analytic_image_condition_3

namespace SemilinearNormComparison
variable (p : ℕ) [Fact p.Prime] {s : ℕ} (m l c w₀ : ℕ)

theorem finite_new_admissible_bidegrees (y : ℕ) : {b : Fin s × Fin m →₀ ℕ | admissible_bidegree p l y w₀ b ∧ ¬ admissible_bidegree p l (y - 1) w₀ b}.Finite :=
  (finite_weight_le s m w₀).subset fun _ h => h.1.2.1

theorem valuation_subrings_over_chart (e : (Fin s → ℤ) × Fin s) : {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (siegel_family_bound p) b ≤ w₀ ∧
    (l + c + ∑ i, (e.1 i).natAbs) * p ^ m < Finsupp.weight (block_coordinate_index p e.2) b}.Finite :=
  (finite_weight_le s m w₀).subset fun _ h => h.1

def filtration_sum_translate (s : ℕ) : Finset (Σ _ : ℕ, Fin s × Fin m →₀ ℕ) :=
  (Finset.Ioc c (w₀ + l)).sigma fun y => (finite_new_admissible_bidegrees p m l w₀ y).toFinset

def box (s w₀ : ℕ) : Finset (Fin s → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(w₀ : ℤ)) w₀

def exists_curve_derivation_bound (s : ℕ) : Finset (Σ _ : (Fin s → ℤ) × Fin s, Fin s × Fin m →₀ ℕ) :=
  (box s w₀ ×ˢ Finset.univ).sigma fun e => (valuation_subrings_over_chart p m l c w₀ e).toFinset

variable {m l c w₀}

theorem mem_box_of_weight_gap {e : Fin s → ℤ} {i₀ : Fin s} {b : Fin s × Fin m →₀ ℕ} (hb : Finsupp.weight (siegel_family_bound p) b ≤ w₀)
    (h : (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (block_coordinate_index p i₀) b) : e ∈ box s w₀ := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have h₁ := (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos m)).trans_lt
    (h.trans_le ((finsupp_weight_mono (relation_coefficient_le_pole i₀) b).trans hb))
  have h₂ := Finset.single_le_sum (f := fun i => (e i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem admissible_bidegree_boundary_count (F : ℕ → ℕ) : ∑ x ∈ filtration_sum_translate p m l c w₀ s, F x.1 =
    ∑ᶠ (y : ℕ) (_ : c < y), {b : Fin s × Fin m →₀ ℕ | admissible_bidegree p l y w₀ b ∧ ¬ admissible_bidegree p l (y - 1) w₀ b}.ncard * F y := by
  rw [finsum_cond_eq_sum_of_cond_iff (t := Finset.Ioc c (w₀ + l)), filtration_sum_translate, Finset.sum_sigma]
  · exact Finset.sum_congr rfl fun y _ => by
      rw [Set.ncard_eq_toFinset_card _ (finite_new_admissible_bidegrees p m l w₀ y), ← smul_eq_mul, ← Finset.sum_const]
  · intro y hy
    obtain ⟨b, hb, hb'⟩ := Set.nonempty_of_ncard_ne_zero (left_ne_zero_of_mul hy)
    refine ⟨fun h => Finset.mem_Ioc.2 ⟨h, ?_⟩, fun h => (Finset.mem_Ioc.1 h).1⟩
    by_contra hle
    exact hb' (admissible_bidegree_congr p l (by omega) (admissible_bidegree_of_bound p l hb.2.1))

theorem block_weight_tail_count (F : ℕ) : ∑ _x ∈ exists_curve_derivation_bound p m l c w₀ s, F =
    ∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s), {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (siegel_family_bound p) b ≤ w₀ ∧
      (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (block_coordinate_index p i₀) b}.ncard * F := by
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset (s := box s w₀), exists_curve_derivation_bound, Finset.sum_sigma, Finset.sum_product]
  · exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by
      rw [Set.ncard_eq_toFinset_card _ (valuation_subrings_over_chart p m l c w₀ (e, i)), Finset.sum_const, smul_eq_mul]
  · intro e he
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    obtain ⟨b, hb, hb'⟩ := Set.nonempty_of_ncard_ne_zero (left_ne_zero_of_mul hi)
    exact mem_box_of_weight_gap p hb hb'

end SemilinearNormComparison
open SemilinearNormComparison

theorem prime_characteristic_polynomial_criterion : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], multivariate_polynomial_of_frame_conditions p K := by
  classical
  intro p _ K _ _ h_arg_1033 h_arg_11187 hLog h_arg_2738 h_loc_10044 h_loc_13674 h_loc_18205 s g H l c' B R _ _ _ Φ 𝒯 hs hg hH hp hc m c
  have hB : 0 < Fintype.card B := Fintype.card_pos_iff.2 ⟨𝒯.root⟩
  obtain ⟨w₀, hw⟩ := h_loc_10044 s g (Fintype.card B * H) l c' hs hg (Nat.mul_pos hB hH) hp (by rwa [← mul_assoc])
  have c0 : 0 < c := by
    refine Nat.mul_pos four_pos (Nat.pos_of_ne_zero fun h => ?_)
    rw [h, pow_zero, Nat.lt_one_iff] at hc
    exact absurd hc (by positivity)
  have adjoint_relation_of_local_coordinates : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  choose h_loc_230 h_loc_3226 h_loc_14253 using fun β h => h_arg_1033 s g H m R Φ _ _ (𝒯.E β h) hg
  obtain ⟨η, hη⟩ : ∃ η : B → Fin m → GradedVanishingFiltration R s m, ∀ β h, η β = h_loc_230 β h :=
    ⟨fun β => if h : β = 𝒯.root then 0 else h_loc_230 β h, fun β h => dif_neg h⟩
  have h_loc_21527 : {b : Fin s × Fin m →₀ ℕ | admissible_bidegree p l c w₀ b}.Finite := (finite_weight_le s m w₀).subset fun _ h => h.2.1
  choose L hL using fun β => exists_linear_frame_iteration 𝒯 η (l * p ^ m) (𝒯.rk β) β
  obtain ⟨E, hE⟩ : ∃ E : B → (h_loc_21527.toFinset × (Fin s → Fin (p ^ m + 1)) → K) →ₗ[K] GradedVanishingFiltration R s m, ∀ β u, E β u =
      iterate_frame_filtration p K 𝒯 η (l * p ^ m) (specialized_monomial_linear_map K h_loc_21527.toFinset (p ^ m) (𝒯.ξ 𝒯.root) u) (𝒯.rk β) β :=
    ⟨fun β => (L β).restrictScalars K ∘ₗ specialized_monomial_linear_map K h_loc_21527.toFinset (p ^ m) (𝒯.ξ 𝒯.root), fun β u => (hL β _).symm⟩
  obtain ⟨Z, int_109⟩ : ∃ Z : B → (Fin s → ℤ) × Fin s → GradedVanishingFiltration R s m →ₗ[R] GradedVanishingFiltration R s m, ∀ β e Q,
      Z β e Q = graded_coordinate_endomorphism p R m e.1 e.2 (polynomial_coordinate_transform_1 p (𝒯.ξ β) (𝒯.coordinate_values β) (l * p ^ m) Q) :=
    ⟨fun β e => (graded_coordinate_endomorphism p R m e.1 e.2).toLinearMap ∘ₗ LinearMap.mulLeft R (C ((∏ i, 𝒯.coordinate_values β i) ^ (l * p ^ m))) ∘ₗ
      (aeval fun v : Fin s × Fin m => (C (𝒯.ξ β v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v : GradedVanishingFiltration R s m)).toLinearMap, fun _ _ _ => rfl⟩
  let Num_100 := fun u β => (∀ b ∈ (E β u).support, admissible_bidegree p l c w₀ b) ∧
    ∀ b, (E β u).coeff b ∈ Φ.F (s * p ^ m + 𝒯.rk β * (25 * g * s * c * p ^ m))
  have pre : ∀ u β, (∀ β', 𝒯.rk β' < 𝒯.rk β → Num_100 u β') → weighted_polynomial_relation_1 (siegel_family_bound p) w₀ (E β u) ∧
      (∀ y ≥ c, ∀ b, admissible_bidegree p l y w₀ b → (E β u).coeff b ∈ Φ.F (s * p ^ m + 25 * g * s ^ 2 * y * p ^ m)) ∧
      ∀ b, admissible_bidegree p l c w₀ b → (E β u).coeff b ∈ Φ.F (s * p ^ m + 𝒯.rk β * (25 * g * s * c * p ^ m)) := by
    intro u β ih
    by_cases h : β = 𝒯.root
    · have co := frame_coefficient_formula K Φ h_loc_21527.toFinset (p ^ m) (fun i => (𝒯.inv 𝒯.root i).2.1) u
      rw [h, hE, iterate_frame_filtration_root]
      exact ⟨fun b hb => (h_loc_21527.mem_toFinset.1 (not_not.1 fun hA => mem_support_iff.1 hb ((co b).2 hA))).2.1,
        fun y _ b _ => Φ.mono (Nat.le_add_right _ _) (co b).1, fun b _ => Φ.mono (Nat.le_add_right _ _) (co b).1⟩
    · obtain ⟨lt, hi, -⟩ := 𝒯.step β h
      obtain ⟨e1, e2⟩ := h_arg_11187 s H m g l c w₀ _ R Φ (𝒯.pos β) _ _ (η β) _ (witt_witness_mul_inverse Φ (𝒯.E β h))
        (witness_mem_filtration Φ _ hg) (witt_witness_mem_filtration Φ _ hg) (by simpa only [hη β h, hi] using h_loc_3226 β h) (ih _ lt).1 (ih _ lt).2
      rw [hE, parent_frame_filtration_bound 𝒯 η _ _ h, ← hE]
      refine ⟨e1, fun y hy b hb => Φ.mono (filtration_cost_le (lt.trans_le (𝒯.algebraic_of_affine_coordinates β)) hy) (e2 y hy b hb),
        fun b hb => Φ.mono ?_ (e2 c le_rfl b hb)⟩
      rw [add_assoc, ← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _
  have good : ∀ u r β, 𝒯.rk β < r → (∀ β', 𝒯.rk β' < r → ∀ x ∈ filtration_sum_translate p m l c w₀ s, (E β' u).coeff x.2 = 0) → Num_100 u β := by
    intro u r
    induction r with
    | zero => exact fun β h => absurd h (Nat.not_lt_zero _)
    | succ r ih =>
      intro β hβ wed_100
      obtain ⟨p1, -, projection_eq_of_bracket_eq_zero⟩ := pre u β fun β' h => ih β' (by omega) fun β'' h' => wed_100 β'' (by omega)
      have sh : ∀ b ∈ (E β u).support, admissible_bidegree p l c w₀ b := fun b hb => by
        by_contra hn
        obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := exists_local_approximation_bound p l (p1 b hb) hn
        exact mem_support_iff.1 hb (wed_100 β hβ ⟨y, b⟩
          (Finset.mem_sigma.2 ⟨Finset.mem_Ioc.2 ⟨mixed_anticommutator_eq_scaled_delta, y2⟩, (Set.Finite.mem_toFinset _).2 h_le_4472⟩))
      refine ⟨sh, fun b => ?_⟩
      by_cases hb : b ∈ (E β u).support
      · exact projection_eq_of_bracket_eq_zero b (sh b hb)
      · rw [notMem_support_iff.1 hb]
        exact zero_mem _
  have twist := fun u β (h : Num_100 u β) => hLog s H m l c w₀ _ R Φ (𝒯.ξ β) (𝒯.coordinate_values β) _ (𝒯.inv β) h.1 h.2
  have small : ∀ u β, Num_100 u β → ∀ b, (polynomial_coordinate_transform_1 p (𝒯.ξ β) (𝒯.coordinate_values β) (l * p ^ m) (E β u)).coeff b ∈
      Φ.F (27 * g * s ^ 2 * c * p ^ m) := fun u β h b =>
    Φ.mono (filtration_cost_le_uniform (𝒯.algebraic_of_affine_coordinates β) hs hg c0) ((twist u β h).2.1 b)
  obtain ⟨u, u0, hu⟩ := h_loc_13674 _ R (B × (filtration_sum_translate p m l c w₀ s ⊕ exists_curve_derivation_bound p m l c w₀ s))
    (fun n => n.2.elim (fun _ => 𝒯.rk n.1) fun _ => s + 1)
    (fun n => n.2.elim (fun x => (lcoeff R x.1.2).restrictScalars K ∘ₗ E n.1)
      fun x => (lcoeff R x.1.2 ∘ₗ Z n.1 x.1.1).restrictScalars K ∘ₗ E n.1)
    (fun n => Φ.F (n.2.elim (fun x => s * p ^ m + 25 * g * s ^ 2 * x.1.1 * p ^ m) fun _ => 27 * g * s ^ 2 * c * p ^ m))
    (fun n => (Φ.fin _).1)
    (by
      rintro ⟨β, x | x⟩ u wed_100
      · obtain ⟨x1, deformed_anticommutator⟩ := Finset.mem_sigma.1 x.2
        exact (pre u β fun β' h => good u _ β' h fun β'' h' x hx => wed_100 (β'', .inl ⟨x, hx⟩) h').2.1 _
          (Finset.mem_Ioc.1 x1).1.le _ ((Set.Finite.mem_toFinset _).1 deformed_anticommutator).1
      · have := (h_arg_2738 s m R x.1.1.1 x.1.1.2 _).2.1 _ (small u β (good u (s + 1) β (Nat.lt_succ_of_le (𝒯.algebraic_of_affine_coordinates β))
          fun β'' h' x hx => wed_100 (β'', .inl ⟨x, hx⟩) h')) x.1.2
        rwa [← int_109] at this)
    (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, ← Set.ncard_eq_toFinset_card _ h_loc_21527]
      refine lt_of_le_of_lt ?_ hw
      rw [← admissible_bidegree_boundary_count p fun y => (52 * g * s ^ 2 * y * p ^ m) ^ s, ← block_weight_tail_count p, Fintype.sum_prod_type,
        mul_assoc (Fintype.card B)]
      refine (Finset.sum_le_card_nsmul _ _ _ fun β _ => ?_).trans_eq (smul_eq_mul _ _)
      rw [Fintype.sum_sum_type, mul_add H, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_coe_sort (filtration_sum_translate p _ l _ w₀ s),
        ← Finset.sum_coe_sort (exists_curve_derivation_bound p _ l _ w₀ s)]
      refine Nat.add_le_add (Finset.sum_le_sum fun x _ => (Φ.fin _).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
        (Finset.sum_le_sum fun x _ => (Φ.fin _).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
      · exact filtration_cost_succ_le_1 hs hg adjoint_relation_of_local_coordinates (c0.trans (Finset.mem_Ioc.1 (Finset.mem_sigma.1 x.2).1).1)
      · have : 0 < g * s ^ 2 * c * p ^ m := by positivity
        change 27 * g * s ^ 2 * c * p ^ m + 1 ≤ 52 * g * s ^ 2 * c * p ^ m
        linarith)
  have all : ∀ β, Num_100 u β := fun β =>
    good u (s + 1) β (Nat.lt_succ_of_le (𝒯.algebraic_of_affine_coordinates β)) fun β' _ x hx => hu (β', .inl ⟨x, hx⟩)
  obtain ⟨⟨a, -⟩, -⟩ := Function.ne_iff.1 u0
  have hw₀ := admissible_bidegree_weight_le p l (h_loc_21527.mem_toFinset.1 a.2)
  refine ⟨coefficient_assembly K _ _ u, fun β => polynomial_coordinate_transform_1 p (𝒯.ξ β) (𝒯.coordinate_values β) (l * p ^ m) (E β u), polynomial_of_coeffs_ne_zero K _ _ u0,
    polynomial_of_coeffs_mem_filtration K p (fun b hb i => ?_) u,
    fun β => ⟨small u β (all β), fun b hb => ((twist u β (all β)).1 b hb).trans hw₀, fun e i₀ b hb => ?_⟩, fun A _ _ z β => ?_⟩
  · have h := (abs_le.1 ((h_loc_21527.mem_toFinset.1 hb).1 i)).2
    have : ((Finsupp.weight (block_coordinate_index p i) b : ℕ) : ℤ) ≤ (((l + c) * p ^ m : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this
  · by_contra hlt
    have h₁ := (h_arg_2738 s m R e i₀ _).1 _ (twist u β (all β)).1 b hb
    have h₂ := hu (β, .inr ⟨⟨(e, i₀), b⟩, Finset.mem_sigma.2 ⟨Finset.mem_product.2
      ⟨mem_box_of_weight_gap p h₁ (not_le.1 hlt), Finset.mem_univ _⟩, (Set.Finite.mem_toFinset _).2 ⟨h₁, not_le.1 hlt⟩⟩⟩)
    exact mem_support_iff.1 hb ((congrArg (·.coeff b) (int_109 β (e, i₀) (E β u))).symm.trans h₂)
  · rw [witt_lift_eval K p _ _ (𝒯.ξ 𝒯.root) z.f _ (z.norm_kronecker_eq_mul 𝒯.root),
      h_loc_18205 s g H m (l * p ^ m) B R Φ 𝒯 η (fun β h => by rw [hη β h]; exact h_loc_14253 β h) _ A z β, ← hE,
      (twist u β (all β)).2.2 A z.f.toRingHom, map_mul, mul_pow, mul_assoc]
    rfl

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
