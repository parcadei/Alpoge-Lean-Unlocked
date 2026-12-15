import P.FilteredWittSumBound_M04092
import P.WeightIntCast_M71712
import P.ScaledCoeffEqWeightedProduct_M92223
import P.MapWittHeadTail_M22150
import P.MonomialWeightSumEqTsum_M57897
import P.IterateFrameFiltrationRoot_M81666
import P.ExtendedExponentZero_M70387
import P.FiniteLinearImageBound_M80711

noncomputable section

namespace ExplicitBounds_1.multivariate_polynomial_hypothesis_3


open MultivariatePolynomial_2 MvPolynomial

section h_arg_6385

variable (p : ℕ) [Fact p.Prime] {s : ℕ} (m l c w₀ : ℕ)

private theorem finite_new_admissible_bidegrees (y : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | admissible_bidegree p l y w₀ b ∧ ¬ admissible_bidegree p l (y - 1) w₀ b}.Finite :=
  (finite_weight_le p s m w₀).subset fun _ h => h.1.2.1

private theorem valuation_subrings_over_chart (e : (Fin s → ℤ) × Fin s) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w₀ ∧
      (l + c + ∑ i, (e.1 i).natAbs) * p ^ m < Finsupp.weight (IntegralPolynomialModel.relation_coefficient p e.2)
          b}.Finite :=
  (finite_weight_le p s m w₀).subset fun _ h => h.1

private def weighted_index_pairs (s : ℕ) : Finset (Σ _ : ℕ, Fin s × Fin m →₀ ℕ) :=
  (Finset.Ioc c (w₀ + l)).sigma fun y => (finite_new_admissible_bidegrees p m l w₀ y).toFinset

private def bounded_multiindices_1 (s w₀ : ℕ) : Finset (Fin s → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(w₀ : ℤ)) w₀

private def exponent_support_indices (s : ℕ) : Finset (Σ _ : (Fin s → ℤ) × Fin s, Fin s × Fin m →₀ ℕ) :=
  (bounded_multiindices_1 s w₀ ×ˢ Finset.univ).sigma fun e => (valuation_subrings_over_chart p m l c w₀ e).toFinset

variable {m l c w₀}

private theorem support_exponent_bounded {e : Fin s → ℤ} {i₀ : Fin s} {b : Fin s × Fin m →₀ ℕ}
    (hb : Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w₀)
    (h : (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i₀) b) :
    e ∈ bounded_multiindices_1 s w₀ := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have h₁ := (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos m)).trans_lt
    (h.trans_le ((finsupp_weight_mono_1 (relation_coefficient_le_pole p i₀) b).trans hb))
  have h₂ := Finset.single_le_sum (f := fun i => (e i).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  omega

private theorem sum_admissible_bidegrees_by_level (F : ℕ → ℕ) :
    ∑ x ∈ weighted_index_pairs p m l c w₀ s, F x.1 = ∑ᶠ (y : ℕ) (_ : c < y),
      {b : Fin s × Fin m →₀ ℕ | admissible_bidegree p l y w₀ b ∧ ¬ admissible_bidegree p l (y - 1) w₀ b}.ncard * F y := by
  rw [finsum_cond_eq_sum_of_cond_iff (t := Finset.Ioc c (w₀ + l)), weighted_index_pairs,
    Finset.sum_sigma]
  · exact Finset.sum_congr rfl fun y _ => by
      rw [Set.ncard_eq_toFinset_card _ (finite_new_admissible_bidegrees p m l w₀ y), ← smul_eq_mul,
        ← Finset.sum_const]
  · intro y hy
    obtain ⟨b, hb, hb'⟩ := Set.nonempty_of_ncard_ne_zero (left_ne_zero_of_mul hy)
    refine ⟨fun h => Finset.mem_Ioc.2 ⟨h, ?_⟩, fun h => (Finset.mem_Ioc.1 h).1⟩
    by_contra hle
    exact hb' (admissible_bidegree_congr p l (by omega) (admissible_bidegree_of_bound p l hb.2.1))

private theorem relation_weight_gt_exponent_bound (F : ℕ) : ∑ _x ∈ exponent_support_indices p m l c w₀ s, F =
    ∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s), {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data
        p) b ≤ w₀ ∧
      (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i₀) b}.ncard *
          F := by
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset (s := bounded_multiindices_1 s w₀), exponent_support_indices, Finset.sum_sigma,
    Finset.sum_product]
  · exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by
      rw [Set.ncard_eq_toFinset_card _ (valuation_subrings_over_chart p m l c w₀ (e, i)), Finset.sum_const,
        smul_eq_mul]
  · intro e he
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    obtain ⟨b, hb, hb'⟩ := Set.nonempty_of_ncard_ne_zero (left_ne_zero_of_mul hi)
    exact support_exponent_bounded p hb hb'

end h_arg_6385

section Arithmetic

private theorem filtration_cost_le {s g T r c y : ℕ} (hr : r + 1 ≤ s) (h_mem_2362 : c ≤ y) :
    s * T + r * (25 * g * s * c * T) + 25 * g * s * y * T ≤ s * T + 25 * g * s ^ 2 * y * T := by
  have h₁ : r * (25 * g * s * c * T) ≤ r * (25 * g * s * y * T) := by gcongr
  have h₂ : (r + 1) * (25 * g * s * y * T) ≤ s * (25 * g * s * y * T) := by gcongr
  nlinarith

private theorem filtration_cost_succ_le_1 {s g T y : ℕ} (hs : 0 < s) (hg : 0 < g) (hT : 0 < T) (hy : 0 < y) :
    s * T + 25 * g * s ^ 2 * y * T + 1 ≤ 52 * g * s ^ 2 * y * T := by
  have h₁ : 1 ≤ g * s * y := Nat.mul_pos (Nat.mul_pos hg hs) hy
  have h₂ : 1 ≤ s * T := Nat.mul_pos hs hT
  have : s * T ≤ g * s * y * (s * T) := Nat.le_mul_of_pos_left _ h₁
  nlinarith [Nat.mul_pos h₁ h₂]

private theorem filtration_cost_le_uniform {s g T r c : ℕ} (hr : r ≤ s) (hg : 0 < g) (hc : 0 < c) :
    s * T + r * (25 * g * s * c * T) + s * c * T ≤ 27 * g * s ^ 2 * c * T := by
  have h₁ : s * T ≤ s * c * T := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hc)
  have h₂ : r * (25 * g * s * c * T) ≤ s * (25 * g * s * c * T) := Nat.mul_le_mul_right _ hr
  have h₃ : s * c * T ≤ g * s ^ 2 * c * T := by
    have : s ≤ g * s ^ 2 := (Nat.le_self_pow two_ne_zero s).trans (Nat.le_mul_of_pos_left _ hg)
    gcongr
  nlinarith

end Arithmetic

theorem witt_auxiliary_polynomial_of_char_p (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    IntegralPolynomialModel.weighted_polynomial_condition_15 p K := by
  classical
  intro s g H l c' B R _ _ _ Φ 𝒯 hs hg hH hp hc m c
  have hB : 0 < Fintype.card B := Fintype.card_pos_iff.2 ⟨𝒯.root⟩
  obtain ⟨w₀, hw⟩ := exists_weight_cutoff p s g (Fintype.card B * H) l c' hs hg
    (Nat.mul_pos hB hH) hp (by rwa [← mul_assoc])
  have c0 : 0 < c := by
    refine Nat.mul_pos four_pos (Nat.pos_of_ne_zero fun h => ?_)
    rw [h, pow_zero, Nat.lt_one_iff] at hc
    exact absurd hc (by positivity)
  have adjoint_relation_of_local_coordinates : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  choose h_loc_230 h_loc_3226 h_loc_14253 using
      fun β (h : β ≠ 𝒯.root) => exists_coordinate_ring_approximation (m := m) (𝒯.exchange β h) hg
  obtain ⟨η, hη⟩ : ∃ η : B → Fin m → IntegralPolynomialModel.polynomial_coordinate_ring R s m, ∀ β h, η β = h_loc_230 β h :=
    ⟨fun β => if h : β = 𝒯.root then 0 else h_loc_230 β h, fun β h => by simp [h]⟩
  have h_loc_21527 : {b : Fin s × Fin m →₀ ℕ | admissible_bidegree p l c w₀ b}.Finite :=
    (finite_weight_le p s m w₀).subset fun _ h => h.2.1
  choose L hL using fun β => exists_linear_frame_iteration 𝒯 η (l * p ^ m) (𝒯.depth β) β
  obtain ⟨E, hE⟩ : ∃ E : B → (h_loc_21527.toFinset × (Fin s → Fin (p ^ m + 1)) → K) →ₗ[K]
      IntegralPolynomialModel.polynomial_coordinate_ring R s m,
      ∀ β u, E β u = iterate_frame_filtration p K 𝒯 η (l * p ^ m)
        (specialized_monomial_linear_map K h_loc_21527.toFinset (p ^ m) (𝒯.ξ 𝒯.root) u) (𝒯.depth β) β :=
    ⟨fun β => (L β).restrictScalars K ∘ₗ specialized_monomial_linear_map K h_loc_21527.toFinset (p ^ m) (𝒯.ξ 𝒯.root),
      fun β u => (hL β _).symm⟩
  obtain ⟨Z, int_109⟩ : ∃ Z : B → (Fin s → ℤ) × Fin s → IntegralPolynomialModel.polynomial_coordinate_ring R s m →ₗ[R]
      IntegralPolynomialModel.polynomial_coordinate_ring R s m, ∀ β e Q,
      Z β e Q = IntegralPolynomialModel.variable_substitution p R m e.1 e.2 (polynomial_coordinate_transform_1 p (𝒯.ξ β) (𝒯.coordinate_values β) (l * p ^ m) Q) :=
    ⟨fun β e => (IntegralPolynomialModel.variable_substitution p R m e.1 e.2).toLinearMap ∘ₗ
      LinearMap.mulLeft R (C ((∏ i, 𝒯.coordinate_values β i) ^ (l * p ^ m))) ∘ₗ
      (aeval fun v : Fin s × Fin m => (C (𝒯.ξ β v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v :
        IntegralPolynomialModel.polynomial_coordinate_ring R s m)).toLinearMap, fun _ _ _ => rfl⟩
  let Num_100 := fun u β => (∀ b ∈ (E β u).support, admissible_bidegree p l c w₀ b) ∧
    ∀ b, (E β u).coeff b ∈ Φ.space (s * p ^ m + 𝒯.depth β * (25 * g * s * c * p ^ m))
  have pre : ∀ u β, (∀ β', 𝒯.depth β' < 𝒯.depth β → Num_100 u β') → weighted_polynomial_relation_1 (IntegralPolynomialModel.prime_local_pole_data p) w₀ (E β
      u) ∧
      (∀ y ≥ c, ∀ b, admissible_bidegree p l y w₀ b →
        (E β u).coeff b ∈ Φ.space (s * p ^ m + 25 * g * s ^ 2 * y * p ^ m)) ∧
      ∀ b, admissible_bidegree p l c w₀ b →
        (E β u).coeff b ∈ Φ.space (s * p ^ m + 𝒯.depth β * (25 * g * s * c * p ^ m)) := by
    intro u β ih
    by_cases h : β = 𝒯.root
    · have co := frame_coefficient_formula K Φ h_loc_21527.toFinset (p ^ m) (fun i => (𝒯.inv 𝒯.root i).2.1) u
      rw [h, hE, iterate_frame_filtration_root]
      exact ⟨fun b hb => (h_loc_21527.mem_toFinset.1
          (not_not.1 fun hA => mem_support_iff.1 hb ((co b).2 hA))).2.1,
        fun y _ b _ => Φ.mono (Nat.le_add_right _ _) (co b).1,
        fun b _ => Φ.mono (Nat.le_add_right _ _) (co b).1⟩
    · obtain ⟨lt, hi, -⟩ := 𝒯.step β h
      obtain ⟨e₁, e₂⟩ := coordinate_ring_inverse_bound Φ (𝒯.pos β) (η β) _
        (witt_witness_mul_inverse (𝒯.exchange β h)) (witness_mem_filtration _ hg) (witt_witness_mem_filtration _ hg)
        (by simpa only [hη β h, hi] using h_loc_3226 β h) (ih _ lt).1 (ih _ lt).2
      rw [hE, parent_frame_filtration_bound 𝒯 η _ _ h, ← hE]
      refine ⟨e₁, fun y hy b hb => Φ.mono (filtration_cost_le (lt.trans_le (𝒯.depth_le β)) hy)
        (e₂ y hy b hb), fun b hb => Φ.mono ?_ (e₂ c le_rfl b hb)⟩
      rw [add_assoc, ← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _
  have good : ∀ u r β, 𝒯.depth β < r → (∀ β', 𝒯.depth β' < r →
      ∀ x ∈ weighted_index_pairs p m l c w₀ s, (E β' u).coeff x.2 = 0) → Num_100 u β := by
    intro u r
    induction r with
    | zero => exact fun β h => absurd h (Nat.not_lt_zero _)
    | succ r ih =>
      intro β hβ wed_100
      obtain ⟨p₁, -, p₃⟩ := pre u β fun β' h => ih β' (by omega) fun β'' h' => wed_100 β'' (by omega)
      have sh : ∀ b ∈ (E β u).support, admissible_bidegree p l c w₀ b := fun b hb => by
        by_contra hn
        obtain ⟨y, y₁, y₂, y₃⟩ := exists_local_approximation_bound p l (p₁ b hb) hn
        exact mem_support_iff.1 hb (wed_100 β hβ ⟨y, b⟩
          (Finset.mem_sigma.2 ⟨Finset.mem_Ioc.2 ⟨y₁, y₂⟩, (Set.Finite.mem_toFinset _).2 y₃⟩))
      refine ⟨sh, fun b => ?_⟩
      by_cases hb : b ∈ (E β u).support
      · exact p₃ b (sh b hb)
      · rw [notMem_support_iff.1 hb]
        exact zero_mem _
  have twist := fun u β (h : Num_100 u β) =>
    filtered_unit_coordinates_bound Φ (𝒯.ξ β) (𝒯.coordinate_values β) (E β u) (𝒯.inv β) h.1 h.2
  have small : ∀ u β, Num_100 u β → ∀ b, (polynomial_coordinate_transform_1 p (𝒯.ξ β) (𝒯.coordinate_values β) (l * p ^ m) (E β u)).coeff b ∈
      Φ.space (27 * g * s ^ 2 * c * p ^ m) := fun u β h b =>
    Φ.mono (filtration_cost_le_uniform (𝒯.depth_le β) hg c0) ((twist u β h).2.1 b)
  obtain ⟨u, u0, hu⟩ := finite_submodule_dimension_estimate (R := R)
    (ι := B × (weighted_index_pairs p m l c w₀ s ⊕ exponent_support_indices p m l c w₀ s))
    (fun n => n.2.elim (fun _ => 𝒯.depth n.1) fun _ => s + 1)
    (fun n => n.2.elim (fun x => (lcoeff R x.1.2).restrictScalars K ∘ₗ E n.1)
      fun x => (lcoeff R x.1.2 ∘ₗ Z n.1 x.1.1).restrictScalars K ∘ₗ E n.1)
    (fun n => Φ.space (n.2.elim (fun x => s * p ^ m + 25 * g * s ^ 2 * x.1.1 * p ^ m)
      fun _ => 27 * g * s ^ 2 * c * p ^ m))
    (fun n => (Φ.finite _).1)
    (by
      rintro ⟨β, x | x⟩ u wed_100
      · obtain ⟨x₁, x₂⟩ := Finset.mem_sigma.1 x.2
        exact (pre u β fun β' h => good u _ β' h fun β'' h' x hx =>
          wed_100 (β'', .inl ⟨x, hx⟩) h').2.1 _
          (Finset.mem_Ioc.1 x₁).1.le _ ((Set.Finite.mem_toFinset _).1 x₂).1
      · have := (weighted_relation_of_local_pole_data p K s m R x.1.1.1 x.1.1.2 _).2.1 _
          (small u β (good u (s + 1) β (Nat.lt_succ_of_le (𝒯.depth_le β))
            fun β'' h' x hx => wed_100 (β'', .inl ⟨x, hx⟩) h')) x.1.2
        rwa [← int_109] at this)
    (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Set.ncard_eq_toFinset_card _ h_loc_21527]
      refine lt_of_le_of_lt ?_ hw
      rw [← sum_admissible_bidegrees_by_level p fun y => (52 * g * s ^ 2 * y * p ^ m) ^ s,
        ← relation_weight_gt_exponent_bound p, Fintype.sum_prod_type, mul_assoc (Fintype.card B)]
      refine (Finset.sum_le_card_nsmul _ _ _ fun β _ => ?_).trans_eq (smul_eq_mul _ _)
      rw [Fintype.sum_sum_type, mul_add H, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_coe_sort (weighted_index_pairs p _ l _ w₀ s),
        ← Finset.sum_coe_sort (exponent_support_indices p _ l _ w₀ s)]
      refine Nat.add_le_add (Finset.sum_le_sum fun x _ => (Φ.finite _).2.trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
        (Finset.sum_le_sum fun x _ => (Φ.finite _).2.trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
      · exact filtration_cost_succ_le_1 hs hg adjoint_relation_of_local_coordinates (c0.trans (Finset.mem_Ioc.1 (Finset.mem_sigma.1 x.2).1).1)
      · have : 0 < g * s ^ 2 * c * p ^ m := by positivity
        change 27 * g * s ^ 2 * c * p ^ m + 1 ≤ 52 * g * s ^ 2 * c * p ^ m
        linarith)
  have all : ∀ β, Num_100 u β := fun β =>
    good u (s + 1) β (Nat.lt_succ_of_le (𝒯.depth_le β)) fun β' _ x hx => hu (β', .inl ⟨x, hx⟩)
  obtain ⟨⟨a, -⟩, -⟩ := Function.ne_iff.1 u0
  have hw₀ := admissible_bidegree_weight_le p l (h_loc_21527.mem_toFinset.1 a.2)
  refine ⟨coefficient_assembly K _ _ u, fun β => polynomial_coordinate_transform_1 p (𝒯.ξ β) (𝒯.coordinate_values β) (l * p ^ m) (E β u),
    polynomial_of_coeffs_ne_zero K _ _ u0, polynomial_of_coeffs_mem_filtration K p (fun b hb i => ?_) u,
    fun β => ⟨small u β (all β), fun b hb => ((twist u β (all β)).1 b hb).trans hw₀,
      fun e i₀ b hb => ?_⟩, fun A _ _ z β => ?_⟩
  · have h := (abs_le.1 ((h_loc_21527.mem_toFinset.1 hb).1 i)).2
    have : ((Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b : ℕ) : ℤ) ≤ (((l + c) * p ^ m : ℕ) : ℤ) :=
        by
      push_cast
      linarith
    exact_mod_cast this
  · by_contra hlt
    have h₁ := (weighted_relation_of_local_pole_data p K s m R e i₀ _).1 _ (twist u β (all β)).1 b hb
    have h₂ := hu (β, .inr ⟨⟨(e, i₀), b⟩, Finset.mem_sigma.2 ⟨Finset.mem_product.2
      ⟨support_exponent_bounded p h₁ (not_le.1 hlt), Finset.mem_univ _⟩,
        (Set.Finite.mem_toFinset _).2 ⟨h₁, not_le.1 hlt⟩⟩⟩)
    exact mem_support_iff.1 hb ((congrArg (·.coeff b) (int_109 β (e, i₀) (E β u))).symm.trans h₂)
  · rw [witt_lift_eval K p _ _ (𝒯.ξ 𝒯.root) z.f _ (z.coeff_zero 𝒯.root),
      parent_frame_coeff_compatibility 𝒯 η (l * p ^ m)
        (fun β h => by rw [hη β h]; exact h_loc_14253 β h) _ A z β, ← hE,
      (twist u β (all β)).2.2 A z.f.toRingHom, map_mul, mul_pow, mul_assoc]
    rfl

end ExplicitBounds_1.multivariate_polynomial_hypothesis_3
