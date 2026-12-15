import P.SeparatingFormFamily_M29179

noncomputable section

namespace w_arith.distance_configuration_condition

open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1
open Equiv

namespace integral_matrix_property_2

def padic_operator_condition {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : FermionicVacuumRelations D z c)
    (a : PadicAlgCl p) (A B C : F → F) : Prop :=
  (∀ g, g = A g ^ 2 + (z - algebraMap _ F a) * B g ^ 2 + 2 * C g) ∧
  (∀ ρ, SmallRangeSequence c a ρ → ParameterFamilyControl (z - algebraMap _ F a) A B C (H.v a ρ)) ∧
  (GeneratedFunctionAlgebra c a → ParameterFamilyControl (z - algebraMap _ F a) A B C (H.u a)) ∧
  ∀ b g, GeneratedFunctionAlgebra c b → H.u b g ≤ 1 → H.u b (A g) ≤ 1 ∧ H.u b (B g) ≤ 1 ∧ H.u b (C g) ≤ 1

def exists_approx_of_decomposition_invariant {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : PolynomialReconstructionConditions l D)
    (s : A.I × PadicAlgCl p) : (F → F) × (F → F) × (F → F) :=
  if h : ∃ T : (F → F) × (F → F) × (F → F), padic_operator_condition (A.H s.1).toFermionicVacuumRelations s.2 T.1 T.2.1 T.2.2 then h.choose
  else (id, id, id)

def reconstruction_operator {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : PolynomialReconstructionConditions l D)
    (s : A.I × PadicAlgCl p) : F → F :=
  lift (A.z s.1 - algebraMap _ F s.2) (exists_approx_of_decomposition_invariant A s).1 (exists_approx_of_decomposition_invariant A s).2.1 (exists_approx_of_decomposition_invariant A s).2.2 ((A.H s.1).δ s.2)

theorem invariant_pair_local_estimate (hS : intermediate_field_valuation_extension_condition) {p : ℕ} [Fact p.Prime] (hp : p = 2) {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    (A : PolynomialReconstructionConditions l D) (hA : A.InvariantPairApproximation) (s : A.I × PadicAlgCl p) (hs : GeneratedFunctionAlgebra (A.c s.1) s.2 ∨ s.2 = 0) :
    padic_operator_condition (A.H s.1).toFermionicVacuumRelations s.2 (exists_approx_of_decomposition_invariant A s).1 (exists_approx_of_decomposition_invariant A s).2.1 (exists_approx_of_decomposition_invariant A s).2.2 := by
  have hex : ∃ T : (F → F) × (F → F) × (F → F), padic_operator_condition (A.H s.1).toFermionicVacuumRelations s.2 T.1 T.2.1 T.2.2 := by
    obtain ⟨η, Φ, he, h_loc_15316, hpr⟩ := hA s.1
    obtain ⟨A', B', C', h⟩ := hS p F D hp (A.z s.1) (A.c s.1) η Φ (A.H s.1).toFermionicVacuumRelations he h_loc_15316 hpr s.2 hs
    exact ⟨(A', B', C'), h⟩
  unfold exists_approx_of_decomposition_invariant
  rw [dif_pos hex]
  exact hex.choose_spec

theorem real_coordinate_to_lex (r : ℝ) (s : ℤ) :
    eta_100 (((Multiplicative.ofAdd (toLex (r, s)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) = r := by
  unfold eta_100
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp

theorem order_to_lex (r : ℝ) (s : ℤ) :
    sum_109 (((Multiplicative.ofAdd (toLex (r, s)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) = -s := by
  unfold sum_109
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp

theorem exists_lex_coordinates_3 (γ : Γ) (hγ : γ ≠ 0) :
    ∃ (r : ℝ) (s : ℤ), γ = (((Multiplicative.ofAdd (toLex (r, s)) :
      Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  exact ⟨(ofLex (Multiplicative.toAdd x)).1, (ofLex (Multiplicative.toAdd x)).2, by simp⟩

theorem one_eq_lex_zero_1 :
    (1 : Γ) = (((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
  rfl

theorem value_coordinates_mul_inv_le (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    eta_100 (γ * δ) = eta_100 γ + eta_100 δ ∧ sum_109 (γ * δ) = sum_109 γ + sum_109 δ ∧ eta_100 γ⁻¹ = -eta_100 γ ∧ sum_109 γ⁻¹ = -sum_109 γ ∧
    (γ ≤ δ ↔ eta_100 γ < eta_100 δ ∨ (eta_100 γ = eta_100 δ ∧ sum_109 δ ≤ sum_109 γ)) ∧
    (eta_100 γ = eta_100 δ → sum_109 γ = sum_109 δ → γ = δ) ∧ eta_100 1 = 0 ∧ sum_109 1 = 0 := by
  obtain ⟨a, m, rfl⟩ := exists_lex_coordinates_3 γ hγ
  obtain ⟨b, n, rfl⟩ := exists_lex_coordinates_3 δ hδ
  have hmul : ((((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) *
      (((Multiplicative.ofAdd (toLex (b, n)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ)) =
      (((Multiplicative.ofAdd (toLex (a + b, m + n)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
    rw [← WithZero.coe_mul, ← ofAdd_add]
    rfl
  have hinv : ((((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ))⁻¹ =
      (((Multiplicative.ofAdd (toLex (-a, -m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
    rw [← WithZero.coe_inv, ← ofAdd_neg]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmul, real_coordinate_to_lex, real_coordinate_to_lex, real_coordinate_to_lex]
  · rw [hmul, order_to_lex, order_to_lex, order_to_lex]
    ring
  · rw [hinv, real_coordinate_to_lex, real_coordinate_to_lex]
  · rw [hinv, order_to_lex, order_to_lex]
  · rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff, real_coordinate_to_lex,
      real_coordinate_to_lex, order_to_lex, order_to_lex]
    simp only [ofLex_toLex, neg_le_neg_iff]
  · rw [real_coordinate_to_lex, real_coordinate_to_lex, order_to_lex, order_to_lex]
    intro h1 h2
    rw [h1, neg_inj.mp h2]
  · rw [one_eq_lex_zero_1, real_coordinate_to_lex]
  · rw [one_eq_lex_zero_1, order_to_lex]
    simp

theorem directional_comparison_and_prime {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData p K F D) (d : S.Dir) :
    (∀ x y, S.w d x ≤ S.w d y → S.wei_121 x ≤ S.wei_121 y) ∧ S.w d (p : F) < 1 := by
  refine ⟨fun x y hxy => ?_, ?_⟩
  · by_cases hx : x = 0
    · rw [hx, map_zero]
      exact zero_le
    by_cases hy : y = 0
    · rw [hy, map_zero] at hxy
      exact absurd ((S.w d).zero_iff.1 (le_antisymm hxy zero_le)) hx
    have hx0 : S.wei_121 x ≠ 0 := (S.wei_121).ne_zero_iff.2 hx
    have hy0 : S.wei_121 y ≠ 0 := (S.wei_121).ne_zero_iff.2 hy
    have hxd : S.w d x ≠ 0 := (S.w d).ne_zero_iff.2 hx
    have h_loc_14963 : S.w d y ≠ 0 := (S.w d).ne_zero_iff.2 hy
    obtain ⟨-, -, -, -, hle, -, -, -⟩ := value_coordinates_mul_inv_le _ _ hxd h_loc_14963
    obtain ⟨-, -, -, -, h_le_5681, h_loc_24718, -, -⟩ := value_coordinates_mul_inv_le _ _ hx0 hy0
    rw [hle, S.size, S.size] at hxy
    rcases hxy with h | ⟨h, -⟩
    · exact h_le_5681.2 (Or.inl h)
    · exact (h_loc_24718 h ((S.sum_compl_eq_zero_1 x).trans (S.sum_compl_eq_zero_1 y).symm)).le
  · by_cases hp : (p : F) = 0
    · rw [hp, map_zero]
      exact zero_lt_one
    have h0 : S.wei_121 (p : F) ≠ 0 := (S.wei_121).ne_zero_iff.2 hp
    have hd : S.w d (p : F) ≠ 0 := (S.w d).ne_zero_iff.2 hp
    obtain ⟨-, -, -, -, hle, -, h1, def_101⟩ := value_coordinates_mul_inv_le 1 (S.wei_121 (p : F)) one_ne_zero h0
    have hlg : eta_100 (S.wei_121 (p : F)) < 0 := by
      by_contra hc
      rw [not_lt] at hc
      refine absurd S.small (not_lt.2 ?_)
      rw [hle, h1, def_101, S.sum_compl_eq_zero_1]
      rcases hc.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, le_rfl⟩
    obtain ⟨-, -, -, -, hle', -, h_loc_21736, -⟩ := value_coordinates_mul_inv_le 1 (S.w d (p : F)) one_ne_zero hd
    refine lt_of_not_ge ?_
    rw [hle', h_loc_21736, S.size]
    rintro (h | ⟨h, -⟩) <;> linarith

theorem rooted_direction_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : PolynomialReconstructionConditions l D)
    {base : Set F} {T : A.I × PadicAlgCl p → Set F} (N : RootedDirectionSystem A base T)
    (h : ∃ x, Nonempty (N.S x).Dir) (x : N.V) : Nonempty (N.S x).Dir := by
  exact ⟨N.up x⟩

theorem projective_family_direction_bound {p : ℕ} [Fact p.Prime] (hp : p = 2) (hF : projective_family_bound) {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} (S : DirectionalValuationData 2 (PadicAlgCl p) F D)
    (d : S.Dir) {z : F} {c a : PadicAlgCl p} (H : FermionicVacuumRelations D z c) (A B C : F → F) (hd : padic_operator_condition H a A B C)
    (hodd : Odd (sum_109 (S.w d (z - algebraMap _ F a))))
    (h_mem_2089 : ∀ g h, (∀ ρ, SmallRangeSequence c a ρ → H.v a ρ g ≤ H.v a ρ h) → S.w d g ≤ S.w d h) :
    QuadraticValuationEstimates (S.w d) (S.δ d) (lift (z - algebraMap _ F a) A B C (S.δ d)) := by
  have h2 : S.w d (2 : F) < 1 := by
    have hB := (directional_comparison_and_prime S d).2
    simpa using hB
  refine hF (PadicAlgCl p) F (S.w d) (S.δ d) (z - algebraMap _ F a) A B C h2 (S.ap d) hodd hd.1 ?_
  intro g
  exact ⟨h_mem_2089 _ _ fun ρ hρ => (hd.2.1 ρ hρ g).1, h_mem_2089 _ _ fun ρ hρ => (hd.2.1 ρ hρ g).2.1,
    h_mem_2089 _ _ fun ρ hρ => (hd.2.1 ρ hρ g).2.2⟩

theorem lex_le_iff_2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ eta_100 a < eta_100 b ∨ (eta_100 a = eta_100 b ∧ sum_109 b ≤ sum_109 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem coordinates_one : eta_100 (1 : Γ) = 0 ∧ sum_109 (1 : Γ) = 0 := by
  constructor <;> simp [eta_100, sum_109] <;> rfl

theorem le_one_of_log_zero {a : Γ} (h0 : eta_100 a = 0) (h1 : 0 ≤ sum_109 a) : a ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (lex_le_iff_2 ha one_ne_zero).2
      (.inr ⟨by rw [h0, coordinates_one.1], by rw [coordinates_one.2]; exact h1⟩)

theorem eq_one_of_ne_zero_of_coordinates_zero {a : Γ} (ha : a ≠ 0) (h0 : eta_100 a = 0) (h1 : sum_109 a = 0) : a = 1 :=
  le_antisymm (le_one_of_log_zero h0 h1.ge)
    ((lex_le_iff_2 one_ne_zero ha).2 (.inr ⟨by rw [h0, coordinates_one.1],
      by rw [coordinates_one.2, h1]⟩))

theorem place_scalar_eq_one_1 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : Place_1 K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  eq_one_of_ne_zero_of_coordinates_zero ((Valuation.ne_zero_iff u).2 ((map_ne_zero (algebraMap K F)).2 hc))
    (hu.1 _) (hu.2 c)

theorem place_scalar_le_one {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : Place_1 K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (place_scalar_eq_one_1 hu hc).le


theorem regular_derivation_direction_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : PolynomialReconstructionConditions l D)
    (hfl : RegularDerivation D) (S : DirectionalValuationData 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd : padic_operator_condition (A.H s.1).toFermionicVacuumRelations s.2 A' B' C') (hδ : S.δ d = (A.H s.1).δ s.2)
    (base : Set F) (hme_109 : A.valuation_condition_at_pair base s (S.w d)) :
    directional_base_condition S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) base d := by
  obtain ⟨P, hP, hw⟩ := hme_109
  have mat_106 : ∀ b ∈ P, Place_1 (PadicAlgCl p) ((A.H s.1).u b) :=
    fun b hb => ((A.H s.1).place b (hP b hb).1).1
  let R : Subalgebra (PadicAlgCl p) F :=
    { carrier := {g | ∀ b ∈ P, (A.H s.1).u b g ≤ 1}
      mul_mem' := fun {x y} hx hy b hb => by
        rw [map_mul]; exact mul_le_one' (hx b hb) (hy b hb)
      one_mem' := fun b _ => by simp
      add_mem' := fun {x y} hx hy b hb =>
        le_trans (Valuation.map_add _ _ _) (max_le (hx b hb) (hy b hb))
      zero_mem' := fun b _ => by simp
      algebraMap_mem' := fun c b hb => place_scalar_le_one (mat_106 b hb) c }
  have hR : ∀ g, g ∈ R ↔ ∀ b ∈ P, (A.H s.1).u b g ≤ 1 := fun g => Iff.rfl
  have h_le_8008 : ∀ x ∈ R, S.δ d x ∈ R := fun x hx b hb => by
    rw [hδ]; exact (A.H s.1).exists_int_of_linear_tests s.2 b x (hP b hb).1 (hx b hb)
  have h2 : (2 : F) = algebraMap (PadicAlgCl p) F 2 := (map_ofNat _ 2).symm
  have h_loc_3341 : (2 : F) ∈ R := by rw [h2]; exact R.algebraMap_mem 2
  have h_loc_11768 : (2 : F)⁻¹ ∈ R := fun b hb => by
    rw [map_inv₀, h2, place_scalar_eq_one_1 (mat_106 b hb) two_ne_zero, inv_one]
  have h_le_6537 : A.z s.1 - algebraMap _ F s.2 ∈ R := fun b hb => by
    have he : A.z s.1 - algebraMap _ F s.2 =
        (A.z s.1 - algebraMap _ F b) + algebraMap _ F (b - s.2) := by rw [map_sub]; ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (place_scalar_le_one (mat_106 b hb) _))
    have hpb := (A.H s.1).place b (hP b hb).1
    exact le_one_of_log_zero (hpb.1.1 _) (by rw [hpb.2]; exact zero_le_one)
  refine ⟨R, fun g hg => ⟨fun b hb => ?_, fun b hb => ?_⟩, fun g hg => ?_⟩
  · by_cases h0 : g = 0
    · simp [h0]
    · rw [eq_one_of_ne_zero_of_coordinates_zero ((Valuation.ne_zero_iff _).2 h0) ((mat_106 b hb).1 g) ((hP b hb).2 g hg)]
  · by_cases h0 : g = 0
    · simp [h0]
    · rw [map_inv₀,
        eq_one_of_ne_zero_of_coordinates_zero ((Valuation.ne_zero_iff _).2 h0) ((mat_106 b hb).1 g) ((hP b hb).2 g hg),
        inv_one]
  have hA : A' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).1
  have hB : B' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).2.1
  have hC : C' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).2.2
  refine ⟨fun b hb => hfl.reg _ (mat_106 b hb) g (hg b hb), h_le_8008 g hg, ?_, hw g hg⟩
  unfold lift
  rw [div_eq_mul_inv]
  refine add_mem (mul_mem (mul_mem (pow_mem hA 2) h_le_6537) (pow_mem hB 2))
    (pow_mem (sub_mem (sub_mem (mul_mem ?_ h_loc_11768) hC) (h_le_8008 _ hC)) 2)
  refine sub_mem (sub_mem (sub_mem (h_le_8008 _ hg) ?_) ?_) ?_
  · exact mul_mem (mul_mem h_loc_3341 hA) (h_le_8008 _ hA)
  · exact mul_mem (mul_mem (mul_mem h_loc_3341 h_le_6537) hB) (h_le_8008 _ hB)
  · exact mul_mem (pow_mem hB 2) (h_le_8008 _ h_le_6537)

theorem place_le_iff_order_ge_1 {F : Type} [Field F] (u : Valuation F Γ) (hu : ∀ g, eta_100 (u g) = 0)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : u g ≤ u h ↔ sum_109 (u h) ≤ sum_109 (u g) := by
  have hg' : u g ≠ 0 := (Valuation.ne_zero_iff u).2 hg
  have hh' : u h ≠ 0 := (Valuation.ne_zero_iff u).2 hh
  rw [(value_coordinates_mul_inv_le (u g) (u h) hg' hh').2.2.2.2.1, hu, hu]
  simp

theorem value_le_one_iff_order_nonneg {F : Type} [Field F] (u : Valuation F Γ) (hu : ∀ g, eta_100 (u g) = 0)
    {g : F} (hg : g ≠ 0) : u g ≤ 1 ↔ 0 ≤ sum_109 (u g) := by
  have h1 := place_le_iff_order_ge_1 u hu hg one_ne_zero
  rwa [map_one, (value_coordinates_mul_inv_le 1 1 one_ne_zero one_ne_zero).2.2.2.2.2.2.2] at h1

theorem order_pow_5 {γ : Γ} (hγ : γ ≠ 0) (k : ℕ) : sum_109 (γ ^ k) = k * sum_109 γ := by
  induction k with
  | zero => simpa using (value_coordinates_mul_inv_le 1 1 one_ne_zero one_ne_zero).2.2.2.2.2.2.2
  | succ k ih =>
    rw [pow_succ, (value_coordinates_mul_inv_le _ _ (pow_ne_zero _ hγ) hγ).2.1, ih]
    push_cast
    ring

theorem order_zpow_1 {γ : Γ} (hγ : γ ≠ 0) (n : ℤ) : sum_109 (γ ^ n) = n * sum_109 γ := by
  cases n with
  | ofNat k => simpa using order_pow_5 hγ k
  | negSucc k =>
    rw [zpow_negSucc, (value_coordinates_mul_inv_le _ _ (pow_ne_zero _ hγ) hγ).2.2.2.1, order_pow_5 hγ]
    rw [Int.negSucc_eq]
    push_cast
    ring

theorem regular_derivation_directional_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : PolynomialReconstructionConditions l D)
    (hfl : RegularDerivation D) (S : DirectionalValuationData 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd : padic_operator_condition (A.H s.1).toFermionicVacuumRelations s.2 A' B' C') (hδ : S.δ d = (A.H s.1).δ s.2)
    (valuation_test_family : Set F) (product_index_transfer : A.directional_valuation_condition_1 valuation_test_family s (S.w d)) :
    directional_valuation_condition_1 S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) valuation_test_family d
      ((A.H s.1).u s.2) := by
  have combine_arithmetic_bounds : GeneratedFunctionAlgebra (A.c s.1) s.2 := product_index_transfer.1
  obtain ⟨mat_106, hπ⟩ := (A.H s.1).place s.2 combine_arithmetic_bounds
  have hlg : ∀ g, eta_100 ((A.H s.1).u s.2 g) = 0 := mat_106.1
  have uniformizer_ne_zero_1 : A.z s.1 - algebraMap (PadicAlgCl p) F s.2 ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    simp [sum_109] at hπ
  have eva_108 : ∀ x : F, x ≠ 0 → (A.H s.1).u s.2 x ≠ 0 :=
    fun x hx => ((Valuation.ne_zero_iff _).2 hx)
  have h_loc_6046 : (A.H s.1).u s.2 (A.z s.1 - algebraMap (PadicAlgCl p) F s.2) ≤ 1 :=
    (value_le_one_iff_order_nonneg _ hlg uniformizer_ne_zero_1).2 (by rw [hπ]; norm_num)
  have h2 : (A.H s.1).u s.2 2 = 1 := by
    have h2K : (2 : PadicAlgCl p) ≠ 0 := two_ne_zero
    have h_loc_7101 : (2 : F) = algebraMap (PadicAlgCl p) F 2 := (map_ofNat _ 2).symm
    have h_le_6587 : (2 : F) ≠ 0 := by
      rw [h_loc_7101]
      exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).2 h2K
    have hA1 := value_coordinates_mul_inv_le 1 1 one_ne_zero one_ne_zero
    refine (value_coordinates_mul_inv_le _ _ (eva_108 _ h_le_6587) one_ne_zero).2.2.2.2.2.1 ?_ ?_
    · rw [hlg, hA1.2.2.2.2.2.2.1]
    · rw [hA1.2.2.2.2.2.2.2, h_loc_7101]
      exact mat_106.2 2
  unfold directional_valuation_condition_1
  refine ⟨mat_106, ⟨_, hπ⟩, ?_, ?_, ?_⟩
  · intro g h_loc_2606
    have hg : g ≠ 0 := by
      rintro rfl
      exact h_loc_2606 (map_zero D)
    have hreg : ∀ x, (A.H s.1).u s.2 x ≤ 1 → (A.H s.1).u s.2 (D x) ≤ 1 :=
      fun x hx => hfl.reg _ mat_106 x hx
    refine ⟨fun h0 => ?_, ?_⟩
    · exact (value_le_one_iff_order_nonneg _ hlg h_loc_2606).1 (hreg g ((value_le_one_iff_order_nonneg _ hlg hg).2 h0))
    · set u := (A.H s.1).u s.2 with hu
      set π := A.z s.1 - algebraMap (PadicAlgCl p) F s.2 with h_arg_5047
      set n := sum_109 (u g) with hn
      set e := g * π ^ (-n) with he
      have he0 : e ≠ 0 := mul_ne_zero hg (zpow_ne_zero _ uniformizer_ne_zero_1)
      have uniformizer_valuation_lt_one : u π ≠ 0 := eva_108 _ uniformizer_ne_zero_1
      have h_loc_22933 : sum_109 (u e) = 0 := by
        rw [he, map_mul, (value_coordinates_mul_inv_le _ _ (eva_108 _ hg) (eva_108 _ (zpow_ne_zero _ uniformizer_ne_zero_1))).2.1, map_zpow₀,
          order_zpow_1 uniformizer_valuation_lt_one, hπ, ← hn]
        ring
      have he1 : u e ≤ 1 := (value_le_one_iff_order_nonneg _ hlg he0).2 h_loc_22933.ge
      have has_independent_restrictions : g = e * π ^ n := by
        rw [he, mul_assoc, ← zpow_add₀ uniformizer_ne_zero_1, neg_add_cancel, zpow_zero, mul_one]
      have h_loc_17149 : D g = D e * π ^ n + e * ((n : F) * (π ^ (n - 1) * D π)) := by
        conv_lhs => rw [has_independent_restrictions]
        rw [Derivation.leibniz, Derivation.leibniz_zpow]
        simp only [smul_eq_mul, zsmul_eq_mul]
        ring
      have hn1 : u (n : F) ≤ 1 := by
        by_cases form_nonneg_of_mem : (n : F) = 0
        · rw [form_nonneg_of_mem, map_zero]
          exact zero_le
        · refine (value_le_one_iff_order_nonneg _ hlg form_nonneg_of_mem).2 ?_
          rw [← map_intCast (algebraMap (PadicAlgCl p) F) n]
          exact (mat_106.2 _).ge
      have h_loc_9478 : u (D π) ≤ 1 := hreg π h_loc_6046
      have hpn : π ^ n = π ^ (n - 1) * π := by
        rw [← zpow_add_one₀ uniformizer_ne_zero_1, sub_add_cancel]
      have hb : u (D g) ≤ u (π ^ (n - 1)) := by
        rw [h_loc_17149]
        apply Valuation.map_add_le
        · rw [Valuation.map_mul u (D e), hpn, Valuation.map_mul u (π ^ (n - 1))]
          calc u (D e) * (u (π ^ (n - 1)) * u π) ≤ u (π ^ (n - 1)) * u π :=
                mul_le_of_le_one_left' (hreg e he1)
            _ ≤ u (π ^ (n - 1)) := mul_le_of_le_one_right' h_loc_6046
        · rw [Valuation.map_mul u e, Valuation.map_mul u (n : F), Valuation.map_mul u (π ^ (n - 1))]
          calc u e * (u (n : F) * (u (π ^ (n - 1)) * u (D π)))
              ≤ u (n : F) * (u (π ^ (n - 1)) * u (D π)) := mul_le_of_le_one_left' he1
            _ ≤ u (π ^ (n - 1)) * u (D π) := mul_le_of_le_one_left' hn1
            _ ≤ u (π ^ (n - 1)) := mul_le_of_le_one_right' h_loc_9478
      have finite_criterion_of_specialization := (place_le_iff_order_ge_1 _ hlg h_loc_2606 (zpow_ne_zero _ uniformizer_ne_zero_1)).1 hb
      rw [map_zpow₀, order_zpow_1 uniformizer_valuation_lt_one, hπ] at finite_criterion_of_specialization
      linarith
  · intro g
    rw [hδ]
    have hc : ∀ x, (A.H s.1).u s.2 ((A.H s.1).δ s.2 x) ≤ (A.H s.1).u s.2 x :=
      fun x => ((A.H s.1).centre s.2 x combine_arithmetic_bounds).1
    refine ⟨hc g, ?_⟩
    have hP := hd.2.2.1 combine_arithmetic_bounds
    set u := (A.H s.1).u s.2 with hu
    set π := A.z s.1 - algebraMap (PadicAlgCl p) F s.2 with h_arg_5047
    set δ := (A.H s.1).δ s.2 with h_arg_13908
    have ha : u (A' g) ^ 2 ≤ u g := by simpa [map_pow] using (hP g).1
    have hb : u π * u (B' g) ^ 2 ≤ u g := by simpa [map_mul, map_pow] using (hP g).2.1
    have hcc : u (C' g) ≤ u g := (hP g).2.2
    have t1 : u (2 * A' g * δ (A' g)) ≤ u g := by
      rw [map_mul, map_mul, h2, one_mul]
      calc u (A' g) * u (δ (A' g)) ≤ u (A' g) * u (A' g) := mul_le_mul_right (hc _) _
        _ = u (A' g) ^ 2 := (sq _).symm
        _ ≤ u g := ha
    have t2 : u (2 * π * B' g * δ (B' g)) ≤ u g := by
      rw [map_mul, map_mul, map_mul, h2, one_mul]
      calc u π * u (B' g) * u (δ (B' g)) ≤ u π * u (B' g) * u (B' g) :=
            mul_le_mul_right (hc _) _
        _ = u π * u (B' g) ^ 2 := by rw [sq, mul_assoc]
        _ ≤ u g := hb
    have matrix_submodule_bound_combined : u (B' g ^ 2 * δ π) ≤ u g := by
      rw [map_mul, map_pow]
      calc u (B' g) ^ 2 * u (δ π) ≤ u (B' g) ^ 2 * u π := mul_le_mul_right (hc _) _
        _ = u π * u (B' g) ^ 2 := mul_comm _ _
        _ ≤ u g := hb
    have hX : u ((δ g - 2 * A' g * δ (A' g) - 2 * π * B' g * δ (B' g) - B' g ^ 2 * δ π) / 2
        - C' g - δ (C' g)) ≤ u g := by
      refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ hcc) ((hc _).trans hcc)
      rw [map_div₀, h2, div_one]
      exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ (hc g) t1) t2) matrix_submodule_bound_combined
    unfold lift
    apply Valuation.map_add_le
    · rw [mul_assoc, map_mul, map_pow, sq (u g)]
      exact mul_le_mul' (by simpa [map_pow] using ha) (by simpa [map_mul, map_pow] using hb)
    · rw [map_pow]
      exact pow_le_pow_left' hX 2
  · intro g hg
    exact ⟨(product_index_transfer.2 g hg).1, (product_index_transfer.2 g hg).2.1⟩

theorem regular_derivation_fiber_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : PolynomialReconstructionConditions l D)
    (hfl : RegularDerivation D) (S : DirectionalValuationData 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd : padic_operator_condition (A.H s.1).toFermionicVacuumRelations s.2 A' B' C') (hδ : S.δ d = (A.H s.1).δ s.2)
    (valuation_test_family : Set F) (product_index_transfer : A.directional_valuation_condition_1 valuation_test_family s (S.w d)) :
    directional_condition S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) valuation_test_family d :=
  ⟨_, regular_derivation_directional_bound A hfl S d s A' B' C' hd hδ valuation_test_family product_index_transfer⟩

theorem base_eq_of_directional_eq {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (d : S.Dir) (x y : F)
    (h : S.w d x = S.w d y) : S.wei_121 x = S.wei_121 y :=
  le_antisymm ((directional_comparison_and_prime S d).1 x y h.le) ((directional_comparison_and_prime S d).1 y x h.ge)

theorem vacuum_relations_map_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} (S : DirectionalValuationData 2 (PadicAlgCl p) F D) (d : S.Dir) {z : F}
    {c a : PadicAlgCl p} (H : FermionicVacuumRelations D z c) (A B C : F → F) (hd : padic_operator_condition H a A B C)
    (hodd : Odd (sum_109 (S.w d (z - algebraMap _ F a))))
    (h_mem_2089 : ∀ g h, (∀ ρ, SmallRangeSequence c a ρ → H.v a ρ g ≤ H.v a ρ h) → S.w d g ≤ S.w d h) :
    place_parameter_condition S.wei_121 (z - algebraMap _ F a) := by
  set t := z - algebraMap _ F a with ht
  have hB := (directional_comparison_and_prime S d).1
  have representation_eq_blocks : sum_109 (0 : Γ) = 0 := by simp [sum_109]
  have exc_101 : t ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, representation_eq_blocks] at hodd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hwt : S.w d t ≠ 0 := (Valuation.ne_zero_iff _).2 exc_101
  refine ⟨exc_101, ?_, ?_⟩
  · intro x y
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    have hwx : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    have hwy : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    have eva_108 : S.w d (x ^ 2) ≠ S.w d (t * y ^ 2) := by
      intro heq
      have h1 := congrArg sum_109 heq
      rw [Valuation.map_pow, Valuation.map_mul, Valuation.map_pow, pow_two, pow_two,
        (value_coordinates_mul_inv_le _ _ hwx hwx).2.1, (value_coordinates_mul_inv_le _ _ hwt (mul_ne_zero hwy hwy)).2.1,
        (value_coordinates_mul_inv_le _ _ hwy hwy).2.1] at h1
      obtain ⟨k, hk⟩ := hodd
      omega
    have hsum := Valuation.map_add_of_distinct_val (S.w d) eva_108
    rw [← Valuation.map_pow, ← Valuation.map_pow, ← Valuation.map_mul]
    rcases le_total (S.w d (x ^ 2)) (S.w d (t * y ^ 2)) with h | h
    · rw [max_eq_right h] at hsum
      rw [max_eq_right (hB _ _ h)]
      exact base_eq_of_directional_eq S d _ _ hsum
    · rw [max_eq_left h] at hsum
      rw [max_eq_left (hB _ _ h)]
      exact base_eq_of_directional_eq S d _ _ hsum
  · intro g
    refine ⟨A g, B g, ?_⟩
    have h1 : g - A g ^ 2 - t * B g ^ 2 = 2 * C g := by
      have := hd.1 g
      linear_combination this
    rw [h1, ← Valuation.map_mul]
    apply hB
    rw [Valuation.map_mul, Valuation.map_mul]
    gcongr
    exact h_mem_2089 _ _ fun ρ hρ => ((hd.2.1 ρ hρ) g).2.2

theorem valuation_of_small_radius_comparison {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c a : PadicAlgCl p} (H : FermionicVacuumRelations D z c)
    (w : Valuation F Γ) (h_mem_2089 : ∀ g h, (∀ ρ, SmallRangeSequence c a ρ → H.v a ρ g ≤ H.v a ρ h) → w g ≤ w h)
    (g : F) : w (D g * (z - algebraMap _ F a)) ≤ w (g * D (z - algebraMap _ F a)) := by
  have hD : D (z - algebraMap _ F a) = D z := by simp
  rw [hD]
  apply h_mem_2089
  intro ρ hρ
  have h_lt_505 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    exact hρ.2.1
  have hg := H.pow_dvd_of_mem_sup_span a ρ hρ Polynomial.X
  rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_one, map_one, map_div₀] at hg
  have wed_100 : H.v a ρ (z - algebraMap _ F a) = H.v a ρ (algebraMap _ F ρ) := by
    have eva_108 : H.v a ρ (algebraMap _ F ρ) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]; exact h_lt_505
    rw [div_eq_one_iff_eq eva_108] at hg
    exact hg
  have hl := H.exists_eval_growth_lipschitz a ρ hρ g
  rw [map_mul, map_mul, wed_100]
  rw [map_mul] at hl
  exact hl

theorem directional_derivative_bound_1 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (t : F) (hB : FinitelyIndexedField S t) (τ : S.Dir → F)
    (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d))) (d : S.Dir) :
    S.wei_121 (D (τ d)) * S.wei_121 t = S.wei_121 (τ d) * S.wei_121 (D t) := by
  have h1 := hB.2 (τ d)
  have h2 := (directional_comparison_and_prime S d).1 _ _ (hlip d t)
  rw [map_mul] at h1
  rw [map_mul, map_mul] at h2
  apply le_antisymm h1
  rw [mul_comm (S.wei_121 (τ d)), mul_comm (S.wei_121 (D (τ d)))]
  exact h2

theorem directional_derivation_lipschitz_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (t : F) (hB : FinitelyIndexedField S t) (h_loc_9617 : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (g : F) (hg : g ≠ 0) (heq : S.wei_121 (D g * t) = S.wei_121 g * S.wei_121 (D t)) (d : S.Dir) :
    D g ≠ 0 ∧
      sum_109 (S.w d g) + sum_109 (S.w d (D (τ d))) ≤ sum_109 (S.w d (D g)) + sum_109 (S.w d (τ d)) := by
  have ht : t ≠ 0 := by
    rintro rfl
    exact h_loc_9617 (map_zero D)
  have h_loc_2606 : D g ≠ 0 := by
    intro h
    rw [h, zero_mul, map_zero] at heq
    exact (mul_ne_zero ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 h_loc_9617))
      heq.symm
  refine ⟨h_loc_2606, ?_⟩
  obtain ⟨h_le_4907, h_arg_1619⟩ := hτ d
  have hrel := directional_derivative_bound_1 S t hB τ hlip d
  have hw0 : S.wei_121 (D g * τ d) = S.wei_121 (g * D (τ d)) := by
    rw [map_mul, map_mul]
    have hc : S.wei_121 t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
    apply mul_right_cancel₀ hc
    rw [map_mul] at heq
    calc S.wei_121 (D g) * S.wei_121 (τ d) * S.wei_121 t = (S.wei_121 (D g) * S.wei_121 t) * S.wei_121 (τ d) := by ac_rfl
      _ = S.wei_121 g * (S.wei_121 (τ d) * S.wei_121 (D t)) := by rw [heq]; ac_rfl
      _ = S.wei_121 g * S.wei_121 (D (τ d)) * S.wei_121 t := by rw [← hrel]; ac_rfl
  have hlg : eta_100 (S.w d (D g * τ d)) = eta_100 (S.w d (g * D (τ d))) := by
    rw [S.size, S.size, hw0]
  have n1 : S.w d (D g * τ d) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero h_loc_2606 h_le_4907)
  have power_growth_estimate_of_le_pow : S.w d (g * D (τ d)) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero hg h_arg_1619)
  rcases ((value_coordinates_mul_inv_le _ _ n1 power_growth_estimate_of_le_pow).2.2.2.2.1).1 (hlip d g) with h | ⟨-, h⟩
  · exact absurd hlg (ne_of_lt h)
  · rw [map_mul, map_mul,
      (value_coordinates_mul_inv_le _ _ ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 h_arg_1619)).2.1,
      (value_coordinates_mul_inv_le _ _ ((Valuation.ne_zero_iff _).2 h_loc_2606) ((Valuation.ne_zero_iff _).2 h_le_4907)).2.1]
      at h
    linarith

theorem finite_directional_derivative_support {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (t : F) (hB : FinitelyIndexedField S t) (h_loc_9617 : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (h1 : ∀ d, sum_109 (S.w d (τ d)) - sum_109 (S.w d (D (τ d))) ≤ 1)
    (g : F) (hg : g ≠ 0) (heq : S.wei_121 (D g * t) = S.wei_121 g * S.wei_121 (D t)) (d : S.Dir)
    (hz : sum_109 (S.w d g) = 0) : 0 ≤ sum_109 (S.w d (D g)) := by
  have h_loc_2606 := (directional_derivation_lipschitz_bound S t hB h_loc_9617 τ hτ hlip g hg heq d).1
  have h_ne_zero_459 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  obtain ⟨c, hc⟩ := S.scale g
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hc
    exact h_ne_zero_459 hc
  have hci : algebraMap K F c⁻¹ ≠ 0 := (map_ne_zero _).2 (inv_ne_zero hc0)
  have hA1 := value_coordinates_mul_inv_le (1 : Γ) 1 one_ne_zero one_ne_zero
  have h_loc_5526 : eta_100 (1 : Γ) = 0 := hA1.2.2.2.2.2.2.1
  have h_loc_1724 : sum_109 (1 : Γ) = 0 := hA1.2.2.2.2.2.2.2
  have h_loc_17149 : D (algebraMap K F c⁻¹ * g) = algebraMap K F c⁻¹ * D g := by
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have h_loc_24568 : S.wei_121 (algebraMap K F c⁻¹ * g) = 1 := by
    rw [map_mul, hc, ← map_mul, ← RingHom.map_mul, inv_mul_cancel₀ hc0, map_one, map_one]
  have h_loc_6711 : sum_109 (S.w d (algebraMap K F c⁻¹)) = 0 := S.const d _
  have h_ne_zero_895 : S.w d (algebraMap K F c⁻¹) ≠ 0 := (Valuation.ne_zero_iff _).2 hci
  have h_loc_16581 : S.w d (algebraMap K F c⁻¹ * g) = 1 := by
    have eva_108 : S.w d (algebraMap K F c⁻¹ * g) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero hci hg)
    refine (value_coordinates_mul_inv_le _ _ eva_108 one_ne_zero).2.2.2.2.2.1 ?_ ?_
    · rw [S.size, h_loc_24568, h_loc_5526]
    · rw [map_mul, (value_coordinates_mul_inv_le _ _ h_ne_zero_895 ((Valuation.ne_zero_iff _).2 hg)).2.1, h_loc_6711, hz,
        h_loc_1724, add_zero]
  obtain ⟨c', hc'⟩ := S.value d _ (le_of_eq h_loc_16581)
  set h := algebraMap K F c⁻¹ * g - algebraMap K F c' with hh
  have h_loc_17854 : D h = algebraMap K F c⁻¹ * D g := by
    rw [hh, map_sub, Derivation.map_algebraMap, sub_zero, h_loc_17149]
  have log_height_linear_family : h ≠ 0 := by
    intro h0
    have := h_loc_17854
    rw [h0, map_zero] at this
    exact mul_ne_zero hci h_loc_2606 this.symm
  have h_ne_zero_530 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).2 log_height_linear_family
  have h_le_905 : eta_100 (S.w d h) ≤ 0 := by
    rcases ((value_coordinates_mul_inv_le _ _ h_ne_zero_530 one_ne_zero).2.2.2.2.1).1 (le_of_lt hc') with h' | ⟨h', -⟩
    · linarith
    · linarith
  have h_le_819 : S.wei_121 h ≤ 1 := by
    refine ((value_coordinates_mul_inv_le _ _ ((Valuation.ne_zero_iff _).2 log_height_linear_family) one_ne_zero).2.2.2.2.1).2 ?_
    rw [h_loc_5526, h_loc_1724, S.sum_compl_eq_zero_1, ← S.size d]
    rcases lt_or_eq_of_le h_le_905 with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_refl _⟩
  have h_ne_zero_597 : S.wei_121 (D t) ≠ 0 := (Valuation.ne_zero_iff _).2 h_loc_9617
  have h_loc_14130 : S.wei_121 (D h * t) = S.wei_121 (D t) := by
    rw [h_loc_17854, mul_assoc, map_mul, heq, ← mul_assoc, ← map_mul, h_loc_24568, one_mul]
  have noe_100 : S.wei_121 (D h * t) ≤ S.wei_121 h * S.wei_121 (D t) := hB.2 h
  have h_loc_8084 : S.wei_121 h * S.wei_121 (D t) ≤ S.wei_121 (D t) := mul_le_of_le_one_left' h_le_819
  have h_loc_4162 : S.wei_121 (D h * t) = S.wei_121 h * S.wei_121 (D t) :=
    le_antisymm noe_100 (by rw [h_loc_14130]; exact h_loc_8084)
  have h_loc_278 : S.wei_121 h = 1 := by
    apply mul_right_cancel₀ h_ne_zero_597
    rw [one_mul, ← h_loc_4162, h_loc_14130]
  have h_le_8857 : 1 ≤ sum_109 (S.w d h) := by
    by_contra hcon
    refine absurd hc'
      (not_lt.2 (((value_coordinates_mul_inv_le _ _ one_ne_zero h_ne_zero_530).2.2.2.2.1).2 (Or.inr ⟨?_, ?_⟩)))
    · rw [h_loc_5526, S.size, h_loc_278, h_loc_5526]
    · rw [h_loc_1724]; omega
  obtain ⟨-, hk⟩ := directional_derivation_lipschitz_bound S t hB h_loc_9617 τ hτ hlip h log_height_linear_family h_loc_4162 d
  have h_loc_8630 : sum_109 (S.w d (D h)) = sum_109 (S.w d (D g)) := by
    rw [h_loc_17854, map_mul, (value_coordinates_mul_inv_le _ _ h_ne_zero_895 ((Valuation.ne_zero_iff _).2 h_loc_2606)).2.1, h_loc_6711,
      zero_add]
  have := h1 d
  linarith

theorem finite_directional_exceptional_set {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (t : F) (hB : FinitelyIndexedField S t) (h_loc_9617 : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (X : Set S.Dir) (h1 : ∀ d, sum_109 (S.w d (τ d)) - sum_109 (S.w d (D (τ d))) ≤ 1)
    (h0 : ∀ d ∈ X, sum_109 (S.w d (τ d)) - sum_109 (S.w d (D (τ d))) ≤ 0) : direction_set_condition_1 S X := by
  refine ⟨t, hB, h_loc_9617, fun g hg heq d => ?_⟩
  obtain ⟨-, hk⟩ := directional_derivation_lipschitz_bound S t hB h_loc_9617 τ hτ hlip g hg heq d
  have ha : sum_109 (S.w d g) - 1 ≤ sum_109 (S.w d (D g)) := by
    have := h1 d
    linarith
  refine ⟨ha, fun h_ne_zero_682 => ?_, fun hX => ?_⟩
  · rcases lt_or_eq_of_le h_ne_zero_682 with hpos | house_zero_2
    · linarith
    · exact finite_directional_derivative_support S t hB h_loc_9617 τ hτ hlip h1 g hg heq d house_zero_2.symm
  · have := h0 d hX
    linarith

theorem coordinate_zero_iff_one (γ : Γ) (hγ : γ ≠ 0) (hl : eta_100 γ = 0) : sum_109 γ = 0 ↔ γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  have hl' : (ofLex (Multiplicative.toAdd x)).1 = 0 := by simpa [eta_100] using hl
  have ho : sum_109 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by simp [sum_109]
  rw [ho, neg_eq_zero, ← WithZero.coe_one, WithZero.coe_inj]
  constructor
  · intro h2
    have hy : ofLex (Multiplicative.toAdd x) = 0 := Prod.ext hl' h2
    have : Multiplicative.toAdd x = 0 := by simpa using congrArg toLex hy
    simpa using congrArg Multiplicative.ofAdd this
  · rintro rfl
    rfl

theorem order_zero_iff_unit {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (wed_100 : Place_1 K v) (g : F) (hg : g ≠ 0) : sum_109 (v g) = 0 ↔ (v g ≤ 1 ∧ v g⁻¹ ≤ 1) := by
  have eva_108 : v g ≠ 0 := (Valuation.ne_zero_iff v).mpr hg
  rw [coordinate_zero_iff_one (v g) eva_108 (wed_100.1 g), map_inv₀, inv_le_one₀ (zero_lt_iff.mpr eva_108)]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

theorem valuation_lt_one_iff_inv_not_le {F : Type} [Field F] (v : Valuation F Γ) (g : F) (hg : g ≠ 0) :
    v g < 1 ↔ ¬ v g⁻¹ ≤ 1 := by
  have eva_108 : v g ≠ 0 := (Valuation.ne_zero_iff v).mpr hg
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr eva_108), not_le]

theorem order_and_smallness_transfer {K F : Type} [Field K] [Field F] [Algebra K F] (v v' : Valuation F Γ)
    (wed_100 : Place_1 K v) (hv' : Place_1 K v') (h : ∀ g, v g ≤ 1 ↔ v' g ≤ 1) (g : F) :
    (sum_109 (v g) ≠ 0 ↔ sum_109 (v' g) ≠ 0) ∧ (v g < 1 ↔ v' g < 1) := by
  by_cases hg : g = 0
  · subst hg
    simp
  refine ⟨?_, ?_⟩
  · rw [not_iff_not, order_zero_iff_unit v wed_100 g hg, order_zero_iff_unit v' hv' g hg, h g, h g⁻¹]
  · rw [valuation_lt_one_iff_inv_not_le v g hg, valuation_lt_one_iff_inv_not_le v' g hg, h g⁻¹]

theorem norm_prime_le_norm_two (p : ℕ) [hp : Fact p.Prime] :
    ‖((p : ℕ) : PadicAlgCl p)‖ ≤ ‖((2 : ℕ) : PadicAlgCl p)‖ := by
  have h : ∀ n : ℕ, ‖((n : ℕ) : PadicAlgCl p)‖ = ‖((n : ℕ) : ℚ_[p])‖ := fun n => by
    rw [← PadicAlgCl.norm_extends p (n : ℚ_[p]), map_natCast]
  rw [h, h]
  by_cases h2 : p = 2
  · subst h2
    exact le_rfl
  · rw [(Padic.norm_natCast_eq_one_iff).2 ((Nat.coprime_primes hp.out Nat.prime_two).2 h2)]
    exact Padic.norm_p_lt_one.le

theorem valuation_at_direction {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} (A : PolynomialReconstructionConditions l D) (s : A.I × PadicAlgCl p)
    {w : Valuation F Γ} (h_mem_2089 : A.InvariantOrthogonalityConditions s w) (x c : PadicAlgCl p) (hc : c ≠ 0)
    (hx : ‖x‖ ≤ ‖((2 : ℕ) : PadicAlgCl p)‖ * ‖c‖) :
    w (algebraMap _ F x) ≤ w ((2 : ℕ) : F) * w (algebraMap _ F c) := by
  have h2 : ((2 : ℕ) : F) = algebraMap _ F ((2 : ℕ) : PadicAlgCl p) := (map_natCast _ _).symm
  rw [h2, ← map_mul, ← map_mul]
  apply h_mem_2089.2.2
  intro ρ _
  set V := (A.H s.1).v s.2 ρ
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, map_zero]
    exact zero_le'
  have eva_108 : ((2 : ℕ) : PadicAlgCl p) * c ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (by norm_num)) hc
  have h1 : V (algebraMap _ F x) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 hx0
  have h3 : V (algebraMap _ F (((2 : ℕ) : PadicAlgCl p) * c)) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 eva_108
  have hlg : eta_100 (V (algebraMap _ F x)) ≤
      eta_100 (V (algebraMap _ F (((2 : ℕ) : PadicAlgCl p) * c))) := by
    rw [(A.H s.1).norm, (A.H s.1).norm, norm_mul]
    exact Real.log_le_log (norm_pos_iff.2 hx0) hx
  have finite_criterion_of_specialization : sum_109 (V (algebraMap _ F (((2 : ℕ) : PadicAlgCl p) * c))) ≤
      sum_109 (V (algebraMap _ F x)) := by
    rw [(A.H s.1).real, (A.H s.1).real]
  rw [(value_coordinates_mul_inv_le _ _ h1 h3).2.2.2.2.1]
  rcases hlg.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, finite_criterion_of_specialization⟩

theorem directional_pair_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : PolynomialReconstructionConditions l D)
    (S : DirectionalValuationData 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (hδ : S.δ d = (A.H s.1).δ s.2) (h_mem_2089 : A.InvariantOrthogonalityConditions s (S.w d)) (valuation_test_family : Set F)
    (product_index_transfer : A.directional_valuation_condition_1 valuation_test_family s (S.w d)) (v : Valuation F Γ) (wed_100 : Place_1 (PadicAlgCl p) v)
    (h_loc_19963 : ∀ g, v g ≤ 1 ↔ (A.H s.1).u s.2 g ≤ 1) :
    valuation_operator_compatibility 2 (PadicAlgCl p) valuation_test_family (S.w d) (S.δ d) v := by
  set u := (A.H s.1).u s.2 with h_arg_6372
  have hu : Place_1 (PadicAlgCl p) u := ((A.H s.1).place s.2 product_index_transfer.1).1
  have blo_104 := order_and_smallness_transfer v u wed_100 hu h_loc_19963
  refine ⟨fun g hg => ⟨fun h => (h_loc_19963 g).2 ((product_index_transfer.2 g hg).2.1 h), fun c hc h =>
    (product_index_transfer.2 g hg).2.2 c hc ((blo_104 (g - algebraMap _ F c)).2.1 h)⟩, ?_⟩
  intro g c hc h
  obtain ⟨t', mem_base_of_mem_dvr_localizations, height_pair_one⟩ := ((A.H s.1).centre s.2 g product_index_transfer.1).2 c hc ((blo_104 _).2.1 h)
  refine ⟨t', ?_, ?_⟩
  · rw [hδ]
    exact (blo_104 _).2.2 mem_base_of_mem_dvr_localizations
  · rw [hδ, (A.H s.1).algebraic_relation_of_cofinite_specializations, ← map_sub]
    exact valuation_at_direction A s h_mem_2089 (t' - c * l c) c hc
      (height_pair_one.trans (mul_le_mul_of_nonneg_right (norm_prime_le_norm_two p) (norm_nonneg _)))

theorem derivative_parameter_ne_zero {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : PolynomialReconstructionConditions l D)
    (hA : A.InvariantPairApproximation) (hfl : RegularDerivation D) (i : A.I) : D (A.z i) ≠ 0 := by
  obtain ⟨η, Φ, he, -, -⟩ := hA i
  intro h
  obtain ⟨c, hc⟩ := hfl.ker _ h
  exact he.free (hc ▸ isAlgebraic_algebraMap c)

end integral_matrix_property_2

theorem integral_matrix_property_2 : integrality_condition_4 := by
  intro hN hS hF p _ F _ _ D hp l A h_cont_47 hfl base T hbase hT
  subst hp
  obtain ⟨t0, -⟩ := A.two A.root
  have h_loc_8439 : D (A.z (A.is_term_eval_section ⟨A.root, t0 true⟩).1) ≠ 0 := integral_matrix_property_2.derivative_parameter_ne_zero A h_cont_47 hfl _
  let base' : Set F := insert (A.z (A.is_term_eval_section ⟨A.root, t0 true⟩).1) (insert 1 base)
  have hsub : ∀ g ∈ base, g ∈ base' := fun g hg =>
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hg)
  let T' : A.I × PadicAlgCl 2 → Set F := fun s => T ((A.H s.1).δ s.2) (integral_matrix_property_2.reconstruction_operator A s)
  obtain ⟨N⟩ := hN 2 F D l A hfl base' T' (Set.Finite.insert _ (Set.Finite.insert _ hbase))
    (fun s => hT _ _)
  have hdir : ∀ x, Nonempty (N.S x).Dir := by
    apply integral_matrix_property_2.rooted_direction_estimate A N
    obtain ⟨x, d, -⟩ := N.full _ (Set.mem_insert _ _) 1
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (by simpa using h_loc_8439)
    exact ⟨x, ⟨d⟩⟩
  have h_mem_2089 : ∀ x (d : (N.S x).Dir), A.InvariantOrthogonalityConditions (N.src ⟨x, d⟩) ((N.S x).w d) :=
    fun x d => (N.difference_eq_sum_self_pairings ⟨x, d⟩).1
  have hδ : ∀ x (d : (N.S x).Dir), (N.S x).δ d = (A.H (N.src ⟨x, d⟩).1).δ (N.src ⟨x, d⟩).2 :=
    fun x d => (N.difference_eq_sum_self_pairings ⟨x, d⟩).2.1
  have h_mem_1416 : ∀ x (d : (N.S x).Dir),
      integral_matrix_property_2.padic_operator_condition (A.H (N.src ⟨x, d⟩).1).toFermionicVacuumRelations (N.src ⟨x, d⟩).2
      (integral_matrix_property_2.exists_approx_of_decomposition_invariant A (N.src ⟨x, d⟩)).1 (integral_matrix_property_2.exists_approx_of_decomposition_invariant A (N.src ⟨x, d⟩)).2.1
      (integral_matrix_property_2.exists_approx_of_decomposition_invariant A (N.src ⟨x, d⟩)).2.2 :=
    fun x d => integral_matrix_property_2.invariant_pair_local_estimate hS rfl A h_cont_47 _ (h_mem_2089 x d).1
  have hq : ∀ x (d : (N.S x).Dir), integral_matrix_property_2.reconstruction_operator A (N.src ⟨x, d⟩) =
      lift (A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2)
        (integral_matrix_property_2.exists_approx_of_decomposition_invariant A (N.src ⟨x, d⟩)).1 (integral_matrix_property_2.exists_approx_of_decomposition_invariant A (N.src ⟨x, d⟩)).2.1
        (integral_matrix_property_2.exists_approx_of_decomposition_invariant A (N.src ⟨x, d⟩)).2.2 ((N.S x).δ d) := by
    intro x d
    rw [hδ x d]
    rfl
  have key : ∀ x (d : (N.S x).Dir),
      T ((N.S x).δ d) (integral_matrix_property_2.reconstruction_operator A (N.src ⟨x, d⟩)) = T' (N.src ⟨x, d⟩) := by
    intro x d
    rw [hδ x d]
  have hDz : ∀ x (d : (N.S x).Dir),
      D (A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) = D (A.z (N.src ⟨x, d⟩).1) := by
    intro x d
    simp
  have eva_108 : ∀ x (d : (N.S x).Dir), A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2 ≠ 0 := by
    intro x d h
    have := (h_mem_2089 x d).2.1
    rw [h, map_zero] at this
    simp [sum_109] at this
  refine ⟨{
    V := N.V
    finite := N.finite
    root := N.root
    S := N.S
    q := fun x d => integral_matrix_property_2.reconstruction_operator A (N.src ⟨x, d⟩)
    frob := ?_
    Edge := N.Edge
    symm := N.symm
    kinds := ?_
    edge := ?_
    conn := N.conn
    eventually_common_zero_condition := fun x => if N.core x then {d | A.drop (N.src ⟨x, d⟩) ((N.S x).w d) ≤ 0} else {N.up x}
    height := N.height
    empty_set_condition := ?_
    side := ?_
    full := ?_
    marks := ?_ }, ?_, ?_⟩
  · intro x d
    try dsimp only
    rw [hq x d]
    exact integral_matrix_property_2.projective_family_direction_bound rfl hF (N.S x) d (A.H _).toFermionicVacuumRelations _ _ _ (h_mem_1416 x d)
      (h_mem_2089 x d).2.1 (h_mem_2089 x d).2.2
  · intro x d
    try dsimp only
    rw [key x d, hq x d]
    rcases N.kinds ⟨x, d⟩ with h | h | h
    · exact Or.inl h
    · obtain ⟨R, h1, h2⟩ := integral_matrix_property_2.regular_derivation_direction_estimate A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _
        (h_mem_1416 x d) (hδ x d) base' h
      exact Or.inr (Or.inl ⟨R, fun g hg => h1 g (hsub g hg), h2⟩)
    · exact Or.inr (Or.inr (integral_matrix_property_2.regular_derivation_fiber_bound A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _
        (h_mem_1416 x d) (hδ x d) _ h))
  · rintro ⟨x, d⟩ ⟨x', d'⟩ h
    obtain ⟨hs, len, hlen, hl⟩ := N.edge _ _ h
    refine ⟨?_, ?_, len, hlen, ?_⟩
    · try dsimp only
      rw [hδ x d, hδ x' d', hs]
    · try dsimp only
      rw [hs]
    · intro g hg
      try dsimp only at hg
      rw [key x d] at hg
      exact hl g hg
  · intro x
    obtain ⟨d0⟩ := hdir x
    refine integral_matrix_property_2.finite_directional_exceptional_set (N.S x)
      (A.z (N.src ⟨x, d0⟩).1 - algebraMap _ F (N.src ⟨x, d0⟩).2) ⟨?_, ?_⟩ ?_
      (fun d => A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) ?_ ?_ _ ?_ ?_
    · exact integral_matrix_property_2.vacuum_relations_map_estimate (N.S x) d0 (A.H _).toFermionicVacuumRelations _ _ _ (h_mem_1416 x d0) (h_mem_2089 x d0).2.1
        (h_mem_2089 x d0).2.2
    · intro g
      rw [← map_mul]
      exact (integral_matrix_property_2.directional_comparison_and_prime (N.S x) d0).1 _ _
        (integral_matrix_property_2.valuation_of_small_radius_comparison (A.H _).toFermionicVacuumRelations _ (h_mem_2089 x d0).2.2 g)
    · rw [hDz]
      exact integral_matrix_property_2.derivative_parameter_ne_zero A h_cont_47 hfl _
    · intro d
      refine ⟨eva_108 x d, ?_⟩
      rw [hDz]
      exact integral_matrix_property_2.derivative_parameter_ne_zero A h_cont_47 hfl _
    · intro d g
      exact integral_matrix_property_2.valuation_of_small_radius_comparison (A.H _).toFermionicVacuumRelations _ (h_mem_2089 x d).2.2 g
    · intro d
      rw [hDz]
      exact (N.difference_eq_sum_self_pairings ⟨x, d⟩).2.2
    · intro d hd
      rw [hDz]
      by_cases hc : N.core x
      · simp only [hc, if_true, Set.mem_setOf_eq] at hd
        exact hd
      · simp only [hc, if_false, Set.mem_singleton_iff] at hd
        subst hd
        exact N.finite_step_measure x hc
  · rintro ⟨x, d⟩ ⟨x', d'⟩ h
    rcases N.side _ _ h with ⟨hc, hu, hh⟩ | ⟨hc, hu⟩ | ⟨hc, -, -, hdr, -⟩
    · right
      refine ⟨?_, hh⟩
      try dsimp only at hc hu ⊢
      rw [if_neg hc, hu]
    · left
      try dsimp only at hc hu ⊢
      rw [if_neg hc, hu]
      rfl
    · left
      try dsimp only at hc hdr ⊢
      rw [if_pos hc]
      exact hdr
  · intro g hg h hh hD
    exact N.full g (hsub g hg) h (hsub h hh) hD
  · rintro v wed_100 ⟨g, hg, finite_criterion_of_specialization⟩
    obtain ⟨i, a, combine_arithmetic_bounds, h_loc_19963⟩ := A.all v wed_100 ⟨g, finite_criterion_of_specialization⟩
    have h_loc_7076 : sum_109 ((A.H i).u a g) ≠ 0 :=
      (integral_matrix_property_2.order_and_smallness_transfer v _ wed_100 ((A.H i).place a combine_arithmetic_bounds).1 h_loc_19963 g).1.1 finite_criterion_of_specialization
    obtain ⟨⟨x, d⟩, lie_weight_generator, product_index_transfer⟩ := N.marks i a combine_arithmetic_bounds ⟨g, hsub g hg, h_loc_7076⟩
    refine ⟨x, d, ?_⟩
    try dsimp only
    rw [key x d]
    rw [← lie_weight_generator] at product_index_transfer
    have h_iff_21 : ∀ g, v g ≤ 1 ↔ (A.H (N.src ⟨x, d⟩).1).u (N.src ⟨x, d⟩).2 g ≤ 1 := by
      rw [lie_weight_generator]
      exact h_loc_19963
    exact integral_matrix_property_2.directional_pair_estimate A (N.S x) d (N.src ⟨x, d⟩) (hδ x d) (h_mem_2089 x d) _ product_index_transfer v wed_100
      h_iff_21
  · refine ⟨fun c => c * l c, fun x d c => ?_⟩
    try dsimp only
    rw [hδ x d, (A.H _).algebraic_relation_of_cofinite_specializations]
  · rintro v wed_100 ⟨g, hg, finite_criterion_of_specialization⟩
    obtain ⟨i, a, combine_arithmetic_bounds, h_loc_19963⟩ := A.all v wed_100 ⟨g, finite_criterion_of_specialization⟩
    have h_loc_7076 : sum_109 ((A.H i).u a g) ≠ 0 :=
      (integral_matrix_property_2.order_and_smallness_transfer v _ wed_100 ((A.H i).place a combine_arithmetic_bounds).1 h_loc_19963 g).1.1 finite_criterion_of_specialization
    obtain ⟨⟨x, d⟩, lie_weight_generator, product_index_transfer⟩ := N.marks i a combine_arithmetic_bounds ⟨g, hsub g hg, h_loc_7076⟩
    refine ⟨x, d, (A.H i).u a, h_loc_19963, ?_⟩
    try dsimp only
    rw [key x d, hq x d]
    rw [← lie_weight_generator] at product_index_transfer
    have hu : (A.H i).u a = (A.H (N.src ⟨x, d⟩).1).u (N.src ⟨x, d⟩).2 := by
      rw [lie_weight_generator]
    rw [hu]
    exact integral_matrix_property_2.regular_derivation_directional_bound A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _ (h_mem_1416 x d)
      (hδ x d) _ product_index_transfer

end w_arith.distance_configuration_condition
