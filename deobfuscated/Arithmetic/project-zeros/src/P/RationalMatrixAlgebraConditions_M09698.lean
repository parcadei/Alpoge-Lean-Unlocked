module

public import P.NormalizedWeightCoordinates_M68843
public import P.ProjCoordinateEq_M26956
public import P.LocalExponentSumSubCorrection_M52190

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

structure RationalMatrixAlgebraConditions (c : ℕ) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) : Prop where
  log_terms_le_fractional_powers : FiniteMeasureScaleBounds c sc g
  exi_138 : (g.β * sc.T) ^ c ≤ sc.G
  bound_trans_eq : sc.G ^ c ≤ sc.ω.Λ
  exists_small_power_specialization : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc

def normalized_weight_forms {κ m : ℕ} (E : Finset (Fin κ → Fin (m + 1) → ℤ)) : Finset (NormalizedWeightCoordinates κ m → ℤ) :=
  E.map (Equiv.curry (Fin κ) (Fin (m + 1)) ℤ).symm.toEmbedding

abbrev has_bounded_valuation_representation {κ m : ℕ} (Q : Fin (m + 1) → ℕ) : Type := ∀ α : NormalizedWeightCoordinates κ m, ZMod (Q α.2)

def denominator_growth_condition {m : ℕ} (K : ℝ) (Q : Fin (m + 1) → ℕ) : Prop :=
  ∀ i : Fin (m + 1), ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
    ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l * K ≤ Q i

def exists_unique_controlled_labelling {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (a : ℤ) (B : has_bounded_valuation_representation (κ := κ) Q) : has_bounded_valuation_representation (κ := κ) Q := fun α =>
  B α + (((∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => α.2 < l),
    ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * ((B (α.1, l)).val : ℤ)) : ℤ) : ZMod (Q α.2))

theorem controlled_labelling_bijective {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (a : ℤ) :
    Function.Bijective (exists_unique_controlled_labelling (κ := κ) (Q := Q) a) := by
  have hS : ∀ (B B' : has_bounded_valuation_representation (κ := κ) Q) (α : NormalizedWeightCoordinates κ m), (∀ β : NormalizedWeightCoordinates κ m, α.2 < β.2 → B β = B' β) →
      exists_unique_controlled_labelling a B α - B α = exists_unique_controlled_labelling a B' α - B' α := by
    intro B B' α h
    simp only [exists_unique_controlled_labelling, add_sub_cancel_left]
    refine congrArg (fun z : ℤ => (z : ZMod (Q α.2))) (Finset.sum_congr rfl fun l hl => ?_)
    rw [h (α.1, l) (Finset.mem_filter.mp hl).2]
  have inj : Function.Injective (exists_unique_controlled_labelling (κ := κ) (Q := Q) a) := by
    intro B B' h
    have key : ∀ k : ℕ, ∀ α : NormalizedWeightCoordinates κ m, m + 1 ≤ (α.2 : ℕ) + k → B α = B' α := by
      intro k
      induction k with
      | zero => intro α hα; have := α.2.isLt; omega
      | succ k ih =>
        intro α hα
        have e := hS B B' α fun β hβ => ih β (by have : (α.2 : ℕ) < β.2 := hβ; omega)
        rw [h] at e
        exact sub_right_injective e
    funext α
    exact key (m + 1) α (by omega)
  have surj : Function.Surjective (exists_unique_controlled_labelling (κ := κ) (Q := Q) a) := by
    intro C
    let T : has_bounded_valuation_representation (κ := κ) Q → has_bounded_valuation_representation (κ := κ) Q := fun B α => C α - (exists_unique_controlled_labelling a B α - B α)
    have hT : ∀ k : ℕ, ∀ α : NormalizedWeightCoordinates κ m, m + 1 ≤ (α.2 : ℕ) + k →
        T^[k] (T 0) α = T^[k] (0 : has_bounded_valuation_representation (κ := κ) Q) α := by
      intro k
      induction k with
      | zero => intro α hα; have := α.2.isLt; omega
      | succ k ih =>
        intro α hα
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact congrArg (C α - ·) (hS (T^[k] (T 0)) (T^[k] 0) α fun β hβ =>
          ih β (by have : (α.2 : ℕ) < β.2 := hβ; omega))
    have hfix : T (T^[m + 1] 0) = T^[m + 1] 0 := by
      rw [(Function.iterate_succ_apply' T (m + 1) 0).symm.trans (Function.iterate_succ_apply T (m + 1) 0)]
      funext α
      exact hT (m + 1) α (by omega)
    obtain ⟨X, hX⟩ : ∃ X, T X = X := ⟨_, hfix⟩
    refine ⟨X, funext fun α => ?_⟩
    have h1 : C α - (exists_unique_controlled_labelling a X α - X α) = X α := congrFun hX α
    linear_combination -h1
  exact ⟨inj, surj⟩

def bounded_residue_data {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (B : has_bounded_valuation_representation (κ := κ) Q) : ∀ α : NormalizedWeightCoordinates κ m, ZMod (Q (Fin.rev α.2)) :=
  fun α => B (α.1, Fin.rev α.2)

theorem residue_map_bijective {κ m : ℕ} {Q : Fin (m + 1) → ℕ} : Function.Bijective (bounded_residue_data (κ := κ) (Q := Q)) := by
  exact (Equiv.piCongrLeft' (fun α : NormalizedWeightCoordinates κ m => ZMod (Q α.2))
    ((Equiv.refl (Fin κ)).prodCongr Fin.revPerm)).bijective

theorem precomp_bijective_preserves_fiber_condition {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {f : Γ' → Γ} (hf : Function.Bijective f) :
    padic_coefficient_condition f := by
  intro c
  have h1 : Nat.card {a // f a = c} = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => Subtype.ext (hf.1 (x.2.trans y.2.symm))⟩,
      ⟨⟨_, (hf.2 c).choose_spec⟩⟩⟩
  rw [h1, one_mul]
  exact (Fintype.card_of_bijective hf).symm

variable {w : com_125.FlatUltrafilterModel}

def siegel_family_of_pair_approximations {sc : RationalUltrascale} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {a : ℕ → ℝ → ℝ≥0}
    (J : ∀ i, w.InvariantPairApproximation sc (Q i) a) : marked_geometric_fiber → Inv_100 w (has_bounded_valuation_representation (κ := κ) Q)
  | some b => FiniteIndexData.exi_108 (exists_unique_controlled_labelling b) (precomp_bijective_preserves_fiber_condition (controlled_labelling_bijective b))
      (Inv_100.wei_100 fun α : NormalizedWeightCoordinates κ m => Inv_100.smul ((m : ℝ≥0) - (α.2 : ℕ)) (J α.2).toEquivariantApproximation.toInv_100)
  | none => FiniteIndexData.exi_108 bounded_residue_data (precomp_bijective_preserves_fiber_condition residue_map_bijective)
      (Inv_100.wei_100 fun α : NormalizedWeightCoordinates κ m => Inv_100.smul ((m : ℝ≥0) - (α.2 : ℕ)) (J (Fin.rev α.2)).toEquivariantApproximation.toInv_100)

def scale_valuation_representation {κ m N : ℕ} {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} {Q : Fin (m + 1) → ℕ} (c : ℤ) (B : has_bounded_valuation_representation (κ := κ) Q)
    (x : EquivariantDomainMap 𝓔 N) : has_bounded_valuation_representation (κ := κ) Q :=
  fun α => B α + ((c * domain_weight_vector 𝓔 N x α : ℤ) : ZMod (Q α.2))

theorem padic_coefficient_condition_of_finite {κ m N : ℕ} [NeZero N] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] :
    padic_coefficient_condition fun p : has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N => scale_valuation_representation 1 p.1 p.2 := by
  intro c
  have e : {p : has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N // scale_valuation_representation 1 p.1 p.2 = c} ≃ EquivariantDomainMap 𝓔 N :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(fun α => c α - ((1 * domain_weight_vector 𝓔 N x α : ℤ) : ZMod (Q α.2)), x), by
        funext α
        exact sub_add_cancel (c α) _⟩
      left_inv := fun p => by
        obtain ⟨⟨B, x⟩, hp⟩ := p
        subst hp
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        funext α
        exact add_sub_cancel_right (B α) _
      right_inv := fun x => rfl }
  have h1 : Nat.card {p : has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N // scale_valuation_representation 1 p.1 p.2 = c} = Fintype.card (EquivariantDomainMap 𝓔 N) :=
    (Nat.card_congr e).trans Nat.card_eq_fintype_card
  exact (congrArg (· * Fintype.card (has_bounded_valuation_representation (κ := κ) Q)) h1).trans
    ((mul_comm _ _).trans (Fintype.card_prod (has_bounded_valuation_representation (κ := κ) Q) (EquivariantDomainMap 𝓔 N)).symm)

def combine_invariant_families {κ m N : ℕ} [NeZero N] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    (J : ∀ α : NormalizedWeightCoordinates κ m, Inv_100 w (ZMod (Q α.2))) : Inv_100 w (EquivariantDomainMap 𝓔 N) :=
  Inv_100.proj (FiniteIndexData.square_corner_bounds_map 1 Prod.fst
    (FiniteIndexData.exi_108 (fun p : has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N => scale_valuation_representation 1 p.1 p.2) padic_coefficient_condition_of_finite (Inv_100.wei_100 J)))

structure CommonModulusApproximation_1 (C c : ℕ) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (ε Θ : ℝ) (r κ m N : ℕ) (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ) :
    Prop where
  ε_pos : 0 < ε
  epsilon_le_one_div_hundred : ε ≤ 1 / 10
  scale_eq_4 : g.η ≤ 1 / 10
  kappa_eq_ceil_inv_sq : κ = ⌈ε⁻¹ ^ 2⌉₊
  r_le_n : r ≤ sc.n
  one_le_m : 1 ≤ m
  index_le_radius : m ≤ r
  r_le : (r : ℝ) ≤ Θ
  kappa_le_theta : (κ : ℝ) ≤ Θ
  inv_epsilon_le_theta : ε⁻¹ ≤ Θ
  log_scale_bound_1 : Real.log sc.Y ≤ Θ
  hundred_le_theta : 100 ≤ Θ
  size_const_le_iterate : (C : ℝ) ≤ Θ
  theta_pow_le_scale : Θ ^ c ≤ sc.T
  span_mul_vec_le : kl ≤ i₀
  index_add_offset_le : i₀ + linear_approximation_filter ≤ g.K
  radius_eq_scaled_exp : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))
  steps_eq_ceil_log_two : linear_approximation_filter = ⌈Real.log 2 / g.η⌉₊
  reindex_apply_2 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊
  eight_le_level : ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N
  log_le_theta : Real.log N ≤ Θ

end ExtendedRiemannHypothesis_1.Filter
