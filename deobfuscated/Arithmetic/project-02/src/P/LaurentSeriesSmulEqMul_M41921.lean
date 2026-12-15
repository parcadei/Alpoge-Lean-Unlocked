import P.ModelLiftingPrinciples_M49747
import P.TorusApproximationOfLinearMaps_M81413

noncomputable section

open scoped LaurentSeries TensorProduct

namespace w_arith.PolynomialLinearAlgebra_1.DifferentialExactness.IndependentSubmodule
open Genus_1 Genus_1.BaseChange

variable {F : Type} [Field F]

theorem order_and_leading_coeff {K : Type} [Field K] {x : K⸨X⸩} {n : ℤ} (hn : x.coeff n ≠ 0)
    (hlt : ∀ m < n, x.coeff m = 0) : x.order = n ∧ x.leadingCoeff = x.coeff n := by
  have hx : x ≠ 0 := by rintro rfl; exact hn (by simp)
  have h1 : x.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero hn
  have h2 : x.order = n := by
    by_contra h
    have h3 := HahnSeries.leadingCoeff_ne_zero.2 hx
    rw [HahnSeries.leadingCoeff_eq] at h3
    exact h3 (hlt _ (lt_of_le_of_ne h1 h))
  exact ⟨h2, by rw [HahnSeries.leadingCoeff_eq, h2]⟩

theorem ne_zero_and_order_eq_neg {K : Type} [Field K] {k : ℕ} {y : K⸨X⸩} (h : laurent_series_condition k y) :
    y ≠ 0 ∧ y.order = -k := by
  have h1 : y.coeff (-(k : ℤ)) ≠ 0 := by rw [h.1]; exact one_ne_zero
  exact ⟨fun h0 => h1 (by simp [h0]), (order_and_leading_coeff h1 h.2).1⟩

theorem laurent_condition_map_2 (E : Type) [Field E] [Algebra F E] {k : ℕ} {y : F⸨X⸩} (h : laurent_series_condition k y) :
    laurent_series_condition k (y.map (algebraMap F E)) :=
  ⟨by simp [h.1], fun n hn => by simp [h.2 n hn]⟩

theorem order_linear_combination_of_max {K : Type} [Field K] (b : ℕ → K⸨X⸩) (l : ℕ →₀ K)
    (hb : ∀ k ∈ l.support, b k ≠ 0 ∧ (b k).order = -k) {k₀ : ℕ} (hk₀ : k₀ ∈ l.support)
    (hmax : ∀ k ∈ l.support, k ≤ k₀) :
    (Finsupp.linearCombination K b l).order = -k₀ ∧
      (Finsupp.linearCombination K b l).leadingCoeff = l k₀ * (b k₀).leadingCoeff := by
  classical
  have hcoeff : ∀ n, (Finsupp.linearCombination K b l).coeff n = ∑ k ∈ l.support, l k * (b k).coeff n := by
    intro n
    rw [Finsupp.linearCombination_apply, Finsupp.sum, HahnSeries.coeff_sum]
    simp [HahnSeries.coeff_smul]
  have hz : ∀ k ∈ l.support, ∀ n : ℤ, n < -(k : ℤ) → (b k).coeff n = 0 := fun k hk n hn =>
    HahnSeries.coeff_eq_zero_of_lt_order (by rw [(hb k hk).2]; exact hn)
  have htop : (Finsupp.linearCombination K b l).coeff (-(k₀ : ℤ)) = l k₀ * (b k₀).leadingCoeff := by
    rw [hcoeff, Finset.sum_eq_single k₀]
    · rw [HahnSeries.leadingCoeff_eq, (hb k₀ hk₀).2]
    · intro k hk eva_108
      have := hmax k hk
      rw [hz k hk _ (by omega), mul_zero]
    · intro h
      exact absurd hk₀ h
  have hei_109 : ∀ m < -(k₀ : ℤ), (Finsupp.linearCombination K b l).coeff m = 0 := by
    intro m hm
    rw [hcoeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    have := hmax k hk
    rw [hz k hk m (by omega), mul_zero]
  have eva_108 : l k₀ * (b k₀).leadingCoeff ≠ 0 :=
    mul_ne_zero (Finsupp.mem_support_iff.1 hk₀) (HahnSeries.leadingCoeff_ne_zero.2 (hb k₀ hk₀).1)
  obtain ⟨h1, h2⟩ := order_and_leading_coeff (htop ▸ eva_108) hei_109
  exact ⟨h1, h2.trans htop⟩

theorem linear_independent_of_distinct_orders {K : Type} [Field K] (b : ℕ → K⸨X⸩) (P : Set ℕ)
    (hb : ∀ k ∈ P, b k ≠ 0 ∧ (b k).order = -k) : LinearIndepOn K b P := by
  rw [linearIndepOn_iff]
  intro l hl h0
  by_contra eva_108
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 eva_108
  have hb' : ∀ k ∈ l.support, b k ≠ 0 ∧ (b k).order = -k := fun k hk => hb k (hl hk)
  have h := (order_linear_combination_of_max b l hb' (l.support.max'_mem hs) (fun k hk => l.support.le_max' k hk)).2
  rw [h0, HahnSeries.leadingCoeff_zero] at h
  exact mul_ne_zero (Finsupp.mem_support_iff.1 (l.support.max'_mem hs))
    (HahnSeries.leadingCoeff_ne_zero.2 (hb' _ (l.support.max'_mem hs)).1) h.symm

theorem algebra_map_mul_laurent_series {K L : Type} [Field K] [Field L] [Algebra K L] (c : K) (y : L⸨X⸩) :
    algebraMap K L⸨X⸩ c * y = algebraMap K L c • y := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_mul_eq_smul]

theorem algebra_map_laurent_eq_smul_one {K L : Type} [Field K] [Field L] [Algebra K L] (c : K) :
    algebraMap K L⸨X⸩ c = algebraMap K L c • (1 : L⸨X⸩) := by
  rw [← algebra_map_mul_laurent_series, mul_one]

theorem laurent_series_smul_eq_mul {K : Type} [Field K] (c : K) (y : K⸨X⸩) : c • y = algebraMap K K⸨X⸩ c * y := by
  rw [algebra_map_mul_laurent_series, Algebra.algebraMap_self, RingHom.id_apply]

theorem laurent_smul_mem {A : Subalgebra F F⸨X⸩} (c : F) {a : F⸨X⸩} (ha : a ∈ A) : c • a ∈ A := by
  have := A.mul_mem (A.algebraMap_mem c) ha
  rwa [algebra_map_mul_laurent_series, Algebra.algebraMap_self, RingHom.id_apply] at this

def series_subalgebra_condition (A : Subalgebra F F⸨X⸩) (k : ℕ) : Prop := ∃ a ∈ A, a ≠ 0 ∧ a.order = -k

open Classical in
def laurent_subalgebra_element (A : Subalgebra F F⸨X⸩) (k : ℕ) : F⸨X⸩ :=
  if h : series_subalgebra_condition A k then (h.choose.leadingCoeff)⁻¹ • h.choose else 0

theorem laurent_subalgebra_element_mem (A : Subalgebra F F⸨X⸩) (k : ℕ) : laurent_subalgebra_element A k ∈ A := by
  unfold laurent_subalgebra_element
  split_ifs with h
  · exact laurent_smul_mem _ h.choose_spec.1
  · exact zero_mem _

theorem laurent_subalgebra_element_normalized {A : Subalgebra F F⸨X⸩} {k : ℕ} (h : series_subalgebra_condition A k) :
    laurent_series_condition k (laurent_subalgebra_element A k) := by
  obtain ⟨-, eva_108, h_loc_11950⟩ := h.choose_spec
  have hlc : h.choose.coeff (-(k : ℤ)) = h.choose.leadingCoeff := by rw [HahnSeries.leadingCoeff_eq, h_loc_11950]
  have h_ne_zero_311 : h.choose.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.2 eva_108
  simp only [laurent_subalgebra_element, h, ↓reduceDIte]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_smul, hlc, smul_eq_mul, inv_mul_cancel₀ h_ne_zero_311]
  · rw [HahnSeries.coeff_smul, HahnSeries.coeff_eq_zero_of_lt_order (by rw [h_loc_11950]; exact hn), smul_zero]

theorem mem_span_laurent_basis {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {x : F⸨X⸩} (hx : x ∈ A) :
    x ∈ Submodule.span F (laurent_subalgebra_element A '' {k | series_subalgebra_condition A k}) := by
  suffices h : ∀ N : ℕ, ∀ x ∈ A, (-x.order).toNat = N →
      x ∈ Submodule.span F (laurent_subalgebra_element A '' {k | series_subalgebra_condition A k}) from h _ x hx rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hx hN
  by_cases hx0 : x = 0
  · rw [hx0]
    exact zero_mem _
  have hxo := hA x hx
  have h_loc_11950 : x.order = -N := by omega
  have hP : series_subalgebra_condition A N := ⟨x, hx, hx0, h_loc_11950⟩
  obtain ⟨hm1, par_101⟩ := laurent_subalgebra_element_normalized hP
  have hy : x - x.leadingCoeff • laurent_subalgebra_element A N ∈ A :=
    sub_mem hx (laurent_smul_mem _ (laurent_subalgebra_element_mem A N))
  have hmem : x.leadingCoeff • laurent_subalgebra_element A N ∈ Submodule.span F (laurent_subalgebra_element A '' {k | series_subalgebra_condition A k}) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨N, hP, rfl⟩)
  suffices uniform_points_of_torsion_orbit_sum : x - x.leadingCoeff • laurent_subalgebra_element A N ∈
      Submodule.span F (laurent_subalgebra_element A '' {k | series_subalgebra_condition A k}) by
    simpa using add_mem uniform_points_of_torsion_orbit_sum hmem
  set y := x - x.leadingCoeff • laurent_subalgebra_element A N with h_arg_2900
  by_cases hy0 : y = 0
  · rw [hy0]
    exact zero_mem _
  have h_loc_16179 : ∀ n ≤ -(N : ℤ), y.coeff n = 0 := by
    intro n hn
    rw [h_arg_2900, HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
    rcases hn.lt_or_eq with h | rfl
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (h_loc_11950 ▸ h), par_101 n h, mul_zero, sub_zero]
    · rw [hm1, mul_one, HahnSeries.leadingCoeff_eq, h_loc_11950, sub_self]
  have hlt : -(N : ℤ) < y.order := by
    by_contra h
    push Not at h
    have h3 := HahnSeries.leadingCoeff_ne_zero.2 hy0
    rw [HahnSeries.leadingCoeff_eq] at h3
    exact h3 (h_loc_16179 _ h)
  have hyo := hA y hy
  exact ih _ (by omega) y hy rfl

theorem map_mem_compatible_extension (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {a : F⸨X⸩} (ha : a ∈ A) :
    a.map (algebraMap F E) ∈ exists_countable_compatible_extension A E :=
  Algebra.subset_adjoin ⟨a, ha, rfl⟩

theorem mem_span_of_laurent_series_extension (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {f : E⸨X⸩}
    (hf : f ∈ exists_countable_compatible_extension A E) :
    f ∈ Submodule.span E ((fun a : F⸨X⸩ => a.map (algebraMap F E)) '' (A : Set F⸨X⸩)) := by
  set S := Submodule.span E ((fun a : F⸨X⸩ => a.map (algebraMap F E)) '' (A : Set F⸨X⸩))
  have hgen : ∀ a ∈ A, a.map (algebraMap F E) ∈ S := fun a ha => Submodule.subset_span ⟨a, ha, rfl⟩
  have hmul : ∀ x ∈ S, ∀ a ∈ A, x * a.map (algebraMap F E) ∈ S := by
    intro x hx a ha
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      show b.map (algebraMap F E) * a.map (algebraMap F E) ∈ S
      rw [← map_series_eq, ← map_series_eq, ← map_mul]
      exact hgen _ (A.mul_mem hb ha)
    | zero => rw [zero_mul]; exact zero_mem _
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul c y _ hy =>
      rw [laurent_series_smul_eq_mul, mul_assoc, ← laurent_series_smul_eq_mul]
      exact Submodule.smul_mem _ c hy
  have h_loc_21190 : ∀ y ∈ S, ∀ x ∈ S, x * y ∈ S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, rfl⟩ := hz
      exact fun x hx => hmul x hx a ha
    | zero => intro x _; rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => intro x hx; rw [mul_add]; exact add_mem (hy x hx) (hz x hx)
    | smul c y _ hy =>
      intro x hx
      rw [laurent_series_smul_eq_mul, mul_left_comm, ← laurent_series_smul_eq_mul]
      exact Submodule.smul_mem _ c (hy x hx)
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    exact hgen a ha
  | algebraMap c =>
    rw [algebra_map_laurent_eq_smul_one, Algebra.algebraMap_self, RingHom.id_apply]
    refine Submodule.smul_mem _ c ?_
    have := hgen 1 A.one_mem
    rwa [← map_series_eq, map_one] at this
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact h_loc_21190 y hy x hx

theorem span_gap_elements_after_base_change (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩}
    (hA : ∀ f ∈ A, f.order ≤ 0) {f : E⸨X⸩} (hf : f ∈ exists_countable_compatible_extension A E) :
    f ∈ Submodule.span E ((fun k => (laurent_subalgebra_element A k).map (algebraMap F E)) '' {k | series_subalgebra_condition A k}) := by
  refine Submodule.span_le.2 (fun y hy => ?_) (mem_span_of_laurent_series_extension E hf)
  obtain ⟨a, ha, rfl⟩ := hy
  have := map_mem_span_range_3 (algebraMap F E) (mem_span_laurent_basis hA ha)
  rwa [Set.image_image] at this

theorem taylor_valuation_estimate (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {f : E⸨X⸩} (hf : f ∈ exists_countable_compatible_extension A E) (eq_zero_of_rat_mul_integral : f ≠ 0) : ∃ a ∈ A, a ≠ 0 ∧ a.order = f.order := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination E).1 (span_gap_elements_after_base_change E hA hf)
  have eva_108 : l ≠ 0 := by rintro rfl; exact eq_zero_of_rat_mul_integral (by simp)
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 eva_108
  have hb : ∀ k ∈ l.support, (laurent_subalgebra_element A k).map (algebraMap F E) ≠ 0 ∧
      ((laurent_subalgebra_element A k).map (algebraMap F E)).order = -k := fun k hk =>
    ne_zero_and_order_eq_neg (laurent_condition_map_2 E (laurent_subalgebra_element_normalized (hl hk)))
  have h := (order_linear_combination_of_max _ l hb (l.support.max'_mem hs) (fun k hk => l.support.le_max' k hk)).1
  have hm := ne_zero_and_order_eq_neg (laurent_subalgebra_element_normalized (hl (l.support.max'_mem hs)))
  exact ⟨_, laurent_subalgebra_element_mem A _, hm.1, hm.2.trans h.symm⟩

theorem exists_laurent_spanning_family (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) :
    ∃ (P : Set ℕ) (e : ℕ → F⸨X⸩), (∀ k ∈ P, e k ∈ A ∧ laurent_series_condition k (e k)) ∧
      ∀ f ∈ exists_countable_compatible_extension A E, f ∈ Submodule.span E ((fun k => (e k).map (algebraMap F E)) '' P) :=
  ⟨{k | series_subalgebra_condition A k}, laurent_subalgebra_element A, fun k hk => ⟨laurent_subalgebra_element_mem A k, laurent_subalgebra_element_normalized hk⟩,
    fun _ hf => span_gap_elements_after_base_change E hA hf⟩

def laurent_series_base_change (L : Type) [Field L] [Algebra F L] : F⸨X⸩ →ₐ[F] L⸨X⸩ :=
  { laurent_scalar_extension (algebraMap F L) with
    commutes' := fun c => by
      change (algebraMap F F⸨X⸩ c).map (algebraMap F L) = _
      rw [algebra_map_laurent_eq_smul_one, algebra_map_laurent_eq_smul_one, submodule_map_smul, Algebra.algebraMap_self,
        RingHom.id_apply, ← map_series_eq, map_one] }

theorem laurent_scalar_tower (E L : Type) [Field E] [Field L] [Algebra F E] [Algebra F L] [Algebra E L]
    [IsScalarTower F E L] :
    @IsScalarTower F E L⸨X⸩ Algebra.toSMul (Algebra.toSMul (R := E)) (Algebra.toSMul (R := F)) :=
  IsScalarTower.of_algebraMap_eq (R := F) (S := E) (A := L⸨X⸩) fun c : F => by
    rw [algebra_map_laurent_eq_smul_one (L := L) c, algebra_map_laurent_eq_smul_one (L := L) (algebraMap F E c),
      ← IsScalarTower.algebraMap_apply]

def laurent_series_base_change_1 (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] : E ⊗[F] A →ₐ[E] E⸨X⸩ :=
  haveI := laurent_scalar_tower (F := F) E E
  Algebra.TensorProduct.lift (Algebra.ofId E E⸨X⸩) ((laurent_series_base_change E).comp A.val) fun _ _ => Commute.all _ _

theorem laurent_base_change_tmul (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] (c : E) (a : A) :
    laurent_series_base_change_1 A E (c ⊗ₜ a) = c • a.1.map (algebraMap F E) := by
  have := laurent_scalar_tower (F := F) E E
  rw [laurent_series_base_change_1, Algebra.TensorProduct.lift_tmul]
  change algebraMap E E⸨X⸩ c * (a.1.map (algebraMap F E)) = _
  rw [algebra_map_mul_laurent_series, Algebra.algebraMap_self, RingHom.id_apply]

theorem laurent_base_change_range (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] :
    (laurent_series_base_change_1 A E).range = exists_countable_compatible_extension A E := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rintro _ ⟨x, rfl⟩
    change laurent_series_base_change_1 A E x ∈ exists_countable_compatible_extension A E
    induction x with
    | tmul c a =>
      rw [laurent_base_change_tmul, laurent_series_smul_eq_mul]
      exact mul_mem (Subalgebra.algebraMap_mem _ c) (map_mem_compatible_extension E a.2)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨1 ⊗ₜ ⟨a, ha⟩, by change laurent_series_base_change_1 A E _ = _; rw [laurent_base_change_tmul, one_smul]⟩

theorem coe_laurent_smul {A : Subalgebra F F⸨X⸩} (c : F) (a : A) : ((c • a : A) : F⸨X⸩) = c • (a : F⸨X⸩) := by
  rw [Subalgebra.coe_smul, Algebra.smul_def, algebra_map_mul_laurent_series, Algebra.algebraMap_self, RingHom.id_apply]

def order_representative (A : Subalgebra F F⸨X⸩) : {k // series_subalgebra_condition A k} → A :=
  fun k => ⟨laurent_subalgebra_element A k, laurent_subalgebra_element_mem A k⟩

theorem linear_independent_laurent_family (A : Subalgebra F F⸨X⸩) : LinearIndependent F (order_representative A) := by
  have hli : LinearIndepOn F (laurent_subalgebra_element A) {k | series_subalgebra_condition A k} :=
    linear_independent_of_distinct_orders _ _ fun k hk => ne_zero_and_order_eq_neg (laurent_subalgebra_element_normalized hk)
  intro l l' h
  apply hli
  have com_102 : ∀ m : {k // series_subalgebra_condition A k} →₀ F, ((Finsupp.linearCombination F (order_representative A) m : A) : F⸨X⸩) =
      Finsupp.linearCombination F (fun k : {k // series_subalgebra_condition A k} => laurent_subalgebra_element A k) m := by
    intro m
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
      AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coe_laurent_smul]
    rfl
  exact (com_102 l).symm.trans ((congrArg Subtype.val h).trans (com_102 l'))

theorem laurent_family_spans_of_order_nonpos {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) :
    ⊤ ≤ Submodule.span F (Set.range (order_representative A)) := by
  rintro ⟨x, hx⟩ -
  have key : ∀ y ∈ Submodule.span F (laurent_subalgebra_element A '' {k | series_subalgebra_condition A k}),
      ∃ hy : y ∈ A, (⟨y, hy⟩ : A) ∈ Submodule.span F (Set.range (order_representative A)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k, hk, rfl⟩ := hz
      exact ⟨laurent_subalgebra_element_mem A k, Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩⟩
    | zero => exact ⟨zero_mem _, zero_mem _⟩
    | add y z _ _ hy hz =>
      obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨coordinate_height_bound_one, hz2⟩ := hz
      exact ⟨add_mem hy1 coordinate_height_bound_one, add_mem hy2 hz2⟩
    | smul c y _ hy =>
      obtain ⟨hy1, hy2⟩ := hy
      refine ⟨laurent_smul_mem c hy1, ?_⟩
      have h := Submodule.smul_mem _ c hy2
      convert h using 1
      exact Subtype.ext (coe_laurent_smul c ⟨y, hy1⟩).symm
  exact (key x (mem_span_laurent_basis hA hx)).2

theorem laurent_base_change_injective {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) (E : Type) [Field E]
    [Algebra F E] : Function.Injective (laurent_series_base_change_1 A E) := by
  set extend_rational_matrix_algebra := Module.Basis.mk (linear_independent_laurent_family A) (laurent_family_spans_of_order_nonpos hA)
  set differential_growth_estimate := Algebra.TensorProduct.basis E extend_rational_matrix_algebra
  set w : {k // series_subalgebra_condition A k} → E⸨X⸩ := fun k => (laurent_subalgebra_element A k).map (algebraMap F E)
  have hli : LinearIndependent E w :=
    linear_independent_of_distinct_orders (fun k => (laurent_subalgebra_element A k).map (algebraMap F E)) {k | series_subalgebra_condition A k}
      fun k hk => ne_zero_and_order_eq_neg (laurent_condition_map_2 E (laurent_subalgebra_element_normalized hk))
  have hφ : ∀ x, laurent_series_base_change_1 A E x = Finsupp.linearCombination E w (differential_growth_estimate.repr x) := by
    intro x
    conv_lhs => rw [← differential_growth_estimate.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.TensorProduct.basis_apply, Module.Basis.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      laurent_base_change_tmul]
    rfl
  intro x y h
  apply differential_growth_estimate.repr.injective
  apply hli
  rw [← hφ, ← hφ, h]

theorem exists_laurent_hom_extension {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E L : Type} [Field E] [Field L]
    [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L] (ι : A →ₐ[F] L⸨X⸩) :
    ∃ ι' : exists_countable_compatible_extension A E →ₐ[E] L⸨X⸩, ∀ a : A, ι' ⟨a.1.map (algebraMap F E), map_mem_compatible_extension E a.2⟩ = ι a := by
  have := laurent_scalar_tower (F := F) E L
  set ψ : E ⊗[F] A →ₐ[E] L⸨X⸩ := Algebra.TensorProduct.lift (Algebra.ofId E L⸨X⸩) ι fun _ _ => Commute.all _ _
  set e := AlgEquiv.ofInjective (laurent_series_base_change_1 A E) (laurent_base_change_injective hA E)
  refine ⟨(ψ.comp e.symm.toAlgHom).comp
    (Subalgebra.equivOfEq _ _ (laurent_base_change_range A E).symm).toAlgHom, fun a => ?_⟩
  have he : (Subalgebra.equivOfEq _ _ (laurent_base_change_range A E).symm ⟨a.1.map (algebraMap F E), map_mem_compatible_extension E a.2⟩) =
      e (1 ⊗ₜ a) := by
    apply Subtype.ext
    change a.1.map (algebraMap F E) = laurent_series_base_change_1 A E (1 ⊗ₜ a)
    rw [laurent_base_change_tmul, one_smul]
  change ψ (e.symm (Subalgebra.equivOfEq _ _ (laurent_base_change_range A E).symm _)) = _
  rw [he, e.symm_apply_apply]
  change Algebra.TensorProduct.lift (Algebra.ofId E L⸨X⸩) ι (fun _ _ => Commute.all _ _) (1 ⊗ₜ a) = ι a
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

end w_arith.PolynomialLinearAlgebra_1.DifferentialExactness.IndependentSubmodule
