import P.CompatibilityOfLocalConditions_M57935

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.IntermediateAlgebras
open MvPolynomial IntermediateField DynamicalSetting_1 Set UniformBounds_1.GeneralPosition_1
variable {k : Type} [Field k] {N : ℕ}

theorem encard_bi_union_le_mul {α β : Type} {s : Set α} (hs : s.Finite) (f : α → Set β) (b : ℕ∞) (h : ∀ i ∈ s, (f i).encard ≤ b) : (⋃ i ∈ s, f i).encard ≤ s.encard * b := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | insert ha _ ih =>
    rw [biUnion_insert, encard_insert_of_notMem ha, add_mul, one_mul, add_comm]
    exact (encard_union_le _ _).trans (add_le_add (h _ (mem_insert _ _)) (ih fun i hi => h i (mem_insert_of_mem _ hi)))

def vanishing_ideal_1 (Z : Set (Fin N → k)) : Ideal (MvPolynomial (Fin N) k) := ⨅ x ∈ Z, RingHom.ker (eval x)
theorem mem_vanishing_ideal_iff {Z : Set (Fin N → k)} {P : MvPolynomial (Fin N) k} : P ∈ vanishing_ideal_1 Z ↔ ∀ x ∈ Z, eval x P = 0 := by
  simp only [vanishing_ideal_1, Ideal.mem_iInf, RingHom.mem_ker]
theorem vanishing_ideal_prime_of_irreducible {X Z : Set (Fin N → k)} (h : Irred_1 X Z) : (vanishing_ideal_1 Z).IsPrime := by
  refine ⟨fun e => ?_, fun {A B} q => ?_⟩
  · obtain ⟨x, hx⟩ := h.2.1
    simpa using mem_vanishing_ideal_iff.1 ((Ideal.eq_top_iff_one _).1 e) x hx
  · simpa only [mem_vanishing_ideal_iff] using h.2.2 A B (mem_vanishing_ideal_iff.1 q)
theorem height_irreducible_le {X Z : Set (Fin N → k)} (h : Irred_1 X Z) : (vanishing_ideal_1 Z).height ≤ N := by
  have := Ideal.height_le_ringKrullDim_of_ne_top (vanishing_ideal_prime_of_irreducible h).ne_top
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  exact WithBot.coe_le_coe.1 this
theorem irreducible_subset {X Z : Set (Fin N → k)} (h : Irred_1 X Z) : Z ⊆ X := by
  obtain ⟨T, rfl⟩ := h.1
  exact fun _ hx => hx.1
theorem local_mean_square_mono {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : GeneralPosition_1.CutOutInWeight_1 δ X) : GeneralPosition_1.CutOutInWeight_1 δ' X := c.imp fun _ c => ⟨fun A hA => (c.1 A hA).trans h, c.2⟩
theorem bounded_arithmetic_theta_mono_congr_1 {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : GeneralPosition_1.Dominates_1 δ X) : GeneralPosition_1.Dominates_1 δ' X := by
  obtain ⟨L, _, _, ξ, a, b, W, h1, h2, h3, h4, h5⟩ := c
  refine ⟨L, inferInstance, inferInstance, ξ, fun i => if q : i.1 < δ then a ⟨i, q⟩ else 0, b, W, h1, fun i => ?_, h3.trans h, h4.trans (le_antisymm ?_ ?_), h5⟩
  · by_cases q : i.1 < δ
    · simpa only [q, dite_true] using (h2 _).trans h
    · simp [q]
  · refine adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨⟨i, i.2.trans_le h⟩, ?_⟩)
    simp only [i.2, dite_true]
  · refine adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_)
    by_cases q : i.1 < δ
    · simp only [q, dite_true]
      exact subset_adjoin k _ ⟨⟨i, q⟩, rfl⟩
    · simp only [q, dite_false, map_zero, zero_div]
      exact zero_mem _

theorem algebraic_independent_of_adjoin_eq_top (μ : ℕ → ℕ) (Q : Set k → Prop)
    (comp : ∀ δ, ∃ B : ℕ, ∀ X : Set (Fin N → k), GeneralPosition_1.CutOutInWeight_1 δ X → ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, Irred_1 X Z ∧ GeneralPosition_1.CutOutInWeight_1 B Z)
    (exists_universal_support_polynomial : ∀ δ, ∃ B : ℕ, ∀ K, Q K → ∀ X : Set (Fin N → k), GeneralPosition_1.CutOutInWeight_1 δ X → GeneralPosition_1.Dominates_1 δ X → ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧
      ∀ x ∈ GeneralPosition_1.poi_100 K X, eval x P = 0) (n : ℕ) : ∀ δ, ∃ B : ℕ, ∀ K, Q K → ∀ X : Set (Fin N → k), GeneralPosition_1.CutOutInWeight_1 δ X → (∀ Z, Irred_1 X Z → (N : ℕ∞) < (vanishing_ideal_1 Z).height + n) →
      ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ B ∧ GeneralPosition_1.poi_100 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred_1 X Z ∧ ∃ e ≤ B, GeneralPosition_1.CutOutInWeight_1 e Z ∧ ¬ GeneralPosition_1.Dominates_1 (μ e) Z := by
  induction n with
  | zero =>
    intro δ
    obtain ⟨B, hB⟩ := comp δ
    refine ⟨B, fun K _ X c h => ?_⟩
    obtain ⟨𝒵, h1, h2, h3⟩ := hB X c
    refine ⟨𝒵, h1, fun x hx => h2.ge hx.1, fun Z int_109 => ((h Z (h3 Z int_109).1).not_ge ?_).elim⟩
    simpa using height_irreducible_le (h3 Z int_109).1
  | succ n ih =>
    intro δ
    obtain ⟨B₁, h₁⟩ := comp δ
    obtain ⟨B₂, h₂⟩ := exists_universal_support_polynomial (max B₁ (μ B₁))
    obtain ⟨B₃, h₃⟩ := ih (max B₁ B₂)
    refine ⟨B₁ * (B₃ + 1) + (B₁ + B₃), fun K hK X c h => ?_⟩
    obtain ⟨𝒵, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := h₁ X c
    have : ∀ Z ∈ 𝒵, ∃ 𝒴 : Set (Set (Fin N → k)), 𝒴.encard ≤ (B₃ + 1 : ℕ) ∧ GeneralPosition_1.poi_100 K Z ⊆ ⋃₀ 𝒴 ∧
        ∀ Y ∈ 𝒴, Irred_1 X Y ∧ ∃ e ≤ B₁ + B₃, GeneralPosition_1.CutOutInWeight_1 e Y ∧ ¬ GeneralPosition_1.Dominates_1 (μ e) Y := fun Z int_109 => by
      obtain ⟨iZ, nat_matrix_cast⟩ := unit_equation_ratio_height_le Z int_109
      by_cases q : GeneralPosition_1.Dominates_1 (μ B₁) Z
      · obtain ⟨P, p1, ⟨x, hx, p2⟩, projection_eq_of_bracket_eq_zero⟩ := h₂ K hK Z (local_mean_square_mono (le_max_left _ _) nat_matrix_cast) (bounded_arithmetic_theta_mono_congr_1 (le_max_right _ _) q)
        obtain ⟨𝒴, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := h₃ K hK {x ∈ Z | eval x P = 0} (by
          obtain ⟨T, hT, rfl⟩ := nat_matrix_cast
          refine ⟨insert P T, forall_mem_insert.2 ⟨p1.trans (le_max_right _ _), fun A hA => (hT A hA).trans (le_max_left _ _)⟩, Set.ext fun y => ?_⟩
          exact and_comm.trans (forall_mem_insert (P := fun A => eval y A = 0)).symm) fun Y iY => by
            have := vanishing_ideal_prime_of_irreducible iZ
            have := vanishing_ideal_prime_of_irreducible iY
            have lt : vanishing_ideal_1 Z < vanishing_ideal_1 Y := ⟨fun A hA => mem_vanishing_ideal_iff.2 fun y hy => mem_vanishing_ideal_iff.1 hA y (irreducible_subset iY hy).1,
              fun le => p2 (mem_vanishing_ideal_iff.1 (le (mem_vanishing_ideal_iff.2 fun y hy => (irreducible_subset iY hy).2)) x hx)⟩
            refine (h Z iZ).trans_le ?_
            rw [Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
            exact add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime lt) le_rfl
        refine ⟨𝒴, mixed_anticommutator_eq_scaled_delta.trans (Nat.cast_le.2 B₃.le_succ), fun y hy => y2 ⟨⟨hy.1, projection_eq_of_bracket_eq_zero y hy⟩, hy.2⟩, fun Y hY => ?_⟩
        obtain ⟨iY, e, he, weierstrass_coordinate_data, log_growth_bound_1⟩ := h_le_4472 Y hY
        refine ⟨⟨?_, iY.2⟩, e, he.trans (Nat.le_add_left _ _), weierstrass_coordinate_data, log_growth_bound_1⟩
        obtain ⟨T, -, hT⟩ := weierstrass_coordinate_data
        exact ⟨T, Set.ext fun y => ⟨fun hy => ⟨irreducible_subset iZ (irreducible_subset iY hy).1, hT.le hy⟩, fun hy => hT.ge hy.2⟩⟩
      · refine ⟨{Z}, by rw [encard_singleton]; exact Nat.one_le_cast.2 B₃.succ_pos, fun y hy => ⟨Z, rfl, hy.1⟩, ?_⟩
        rintro _ rfl
        exact ⟨iZ, B₁, Nat.le_add_right _ _, nat_matrix_cast, q⟩
    choose! f f1 f2 map_ring_bifiltration_exp_mul_exp using this
    refine ⟨⋃ Z ∈ 𝒵, f Z, (encard_bi_union_le_mul (finite_of_encard_le_coe map_zeta_ratio_inv_action) f _ f1).trans ?_, fun x hx => ?_, fun Y hY => ?_⟩
    · refine (mul_le_mul' map_zeta_ratio_inv_action le_rfl).trans ?_
      rw [← Nat.cast_mul]
      exact Nat.cast_le.2 (Nat.le_add_right _ _)
    · obtain ⟨Z, int_109, hermitian_lie_family⟩ := determinant_product_equations_of_fintype.ge hx.1
      obtain ⟨Y, hY, index_weight_2⟩ := f2 Z int_109 ⟨hermitian_lie_family, hx.2⟩
      exact ⟨Y, mem_biUnion int_109 hY, index_weight_2⟩
    · obtain ⟨Z, int_109, hY⟩ := mem_iUnion₂.1 hY
      obtain ⟨iY, e, he, q⟩ := map_ring_bifiltration_exp_mul_exp Z int_109 Y hY
      exact ⟨iY, e, he.trans (Nat.le_add_left _ _), q⟩

theorem uniform_valuation_bound_4 : UniformBounds_1.intermediate_valuation_condition_43 := by
  intro comp exists_universal_support_polynomial μ k _ _ _ N δ d
  obtain ⟨B, hB⟩ := algebraic_independent_of_adjoin_eq_top μ (fun K => ∃ t : Set k, AlgebraicIndepOn ℚ id t ∧ ∃ K' : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K' ≤ d ∧ K = K') (comp k N)
    (fun δ => (exists_universal_support_polynomial k N δ d).imp fun B hB K ⟨t, ht, K', hK, e⟩ => e ▸ hB t ht K' hK) (N + 1) δ
  exact ⟨B, fun t ht K hK X c => hB K ⟨t, ht, K, hK, rfl⟩ X c fun Z _ => (Nat.cast_lt.2 N.lt_succ_self).trans_le le_add_self⟩

end UniformBounds_1.IntermediateAlgebras
