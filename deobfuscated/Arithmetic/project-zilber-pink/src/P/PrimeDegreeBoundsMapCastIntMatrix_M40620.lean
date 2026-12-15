module

public import P.PrimeDegreeBoundsMapCastIntMatrix_M11015

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteBlockFamilies
open Flat (half_support_integral)

variable {S : Type} [Fintype S] {μ : S → ℚ} {a b : FiniteVariableFamily} {φ : S → ∀ v, a.X v} {ψ : S → ∀ v, b.X v}

def weighted_joint_law (a : FiniteVariableFamily) (μ : S → ℚ) (φ : S → ∀ v, a.X v) : Prop :=
  ∀ x, a.T x = ∑ s, haveI := Classical.propDecidable (x = φ s); if x = φ s then μ s else 0

def block_sum_compatible (a : FiniteVariableFamily) (φ : S → ∀ v, a.X v) (p : double_block_equiv) {M : Type} (scaled_pair_sum : S → M) : Prop :=
  ∀ s s', (∀ v, a.y v = p → φ s v = φ s' v) → scaled_pair_sum s = scaled_pair_sum s'

theorem weighted_joint_law.exists_coordinate_representative (h : weighted_joint_law a μ φ) {x} (hx : a.T x ≠ 0) : ∃ s, x = φ s := by
  by_contra! eva_108
  exact hx <| (h x).trans <| sum_eq_zero fun s _ => ite_eq_right (eva_108 s)

theorem weighted_joint_law_of_support (hφ : Function.Injective φ) (h1 : ∀ s, a.T (φ s) = μ s)
    (h0 : ∀ x, a.T x ≠ 0 → ∃ s, x = φ s) : weighted_joint_law a μ φ := by
  intro x
  by_cases hx : ∃ s, x = φ s
  · obtain ⟨s, rfl⟩ := hx
    rw [h1, sum_eq_single s (fun t _ ht => ite_eq_right fun e => ht (hφ e).symm) (by simp),
      ite_eq_left rfl]
  · rw [sum_eq_zero fun s _ => ite_eq_right fun e => hx ⟨s, e⟩]
    by_contra h2
    exact hx (h0 x h2)

theorem weighted_joint_law.up (h : weighted_joint_law a μ φ) (c : ℝ) : weighted_joint_law (a.up c) μ φ :=
  h

theorem weighted_joint_law.exists_integral_reindexing {S' : Type} [Fintype S'] (h : weighted_joint_law a μ φ) (e : S' ≃ S) :
    weighted_joint_law a (μ ∘ e) (φ ∘ e) :=
  fun x => (h x).trans (e.sum_comp _).symm

theorem weighted_joint_law.exists_algebraically_closed_lift {S' : Type} [Fintype S'] (h : weighted_joint_law a μ φ) {f : S' → S}
    (hf : Function.Injective f) (h0 : ∀ s ∉ Set.range f, μ s = 0) : weighted_joint_law a (μ ∘ f) (φ ∘ f) :=
  fun x => (h x).trans
    (Fintype.sum_of_injective f hf _ _ (fun s hs => by simp [h0 s hs]) fun _ => rfl).symm

theorem weighted_joint_law.expectation_eq_zero_of_is_empty [IsEmpty S] (h : weighted_joint_law a μ φ) (F : Flat) (G : ℝ) : a.ex F G = 0 :=
  FiniteVariableFamily.ex_eq_zero_of_scale_eq_zero F G <| funext fun x => by simp [h x]

theorem up_apply (a : FiniteVariableFamily) (c : ℝ) (x) : (a.up c).norm_sum_le_homogeneous_card x = a.norm_sum_le_homogeneous_card x + c :=
  (add_assoc _ _ _).symm

open Classical in
def common_placement_of_maps (a b : FiniteVariableFamily) (φ : S → ∀ v, a.X v) (ψ : S → ∀ v, b.X v) : CommonPlacement ℚ a.X b.X a.y b.y where
  Z := (univ.image a.y ∪ univ.image b.y : Finset double_block_equiv)
  place z := z
  p v := ⟨a.y v, by simp⟩
  p' v := ⟨b.y v, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ s, (∀ v, a.y v = z → x v = φ s v) ∧ ∀ v, b.y v = z → x' v = ψ s v then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun s => and_congr ?_ ?_) rfl rfl
    · exact forall_congr' fun v => forall_congr' fun wed_100 => by rw [h v (Subtype.ext wed_100)]
    · exact forall_congr' fun v => forall_congr' fun wed_100 => by rw [h' v (Subtype.ext wed_100)]

theorem eq_of_block_entries_ne_zero (hk : ∀ v, block_sum_compatible b ψ (a.y v) fun s => φ s v) {x} {s : S}
    (h : ∀ z, (common_placement_of_maps a b φ ψ).A z x (ψ s) ≠ 0) : x = φ s := by
  funext v
  have := h ((common_placement_of_maps a b φ ψ).p v)
  simp only [common_placement_of_maps, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at this
  obtain ⟨t, hx, hψ⟩ := this
  rw [hx v rfl]
  exact hk v t s fun u hu => (hψ u hu).symm

open Classical in
theorem prod_entries_eq_indicator (hk : ∀ v, block_sum_compatible b ψ (a.y v) fun s => φ s v) (x) (s : S) :
    ∏ z, (common_placement_of_maps a b φ ψ).A z x (ψ s) = if x = φ s then 1 else 0 := by
  split_ifs with hxs
  · subst hxs
    exact prod_eq_one fun z _ => ite_eq_left ⟨s, fun _ _ => rfl, fun _ _ => rfl⟩
  · rw [prod_eq_zero_iff]
    by_contra! eva_108
    exact hxs (eq_of_block_entries_ne_zero hk fun z => eva_108 z (mem_univ z))

theorem weighted_joint_law.prime_degree_bounds_map_cast_int_matrix (ha : weighted_joint_law a μ φ) (hb : weighted_joint_law b μ ψ)
    (hk : ∀ v, block_sum_compatible b ψ (a.y v) fun s => φ s v)
    (hw : ∀ s, a.norm_sum_le_homogeneous_card (φ s) ≤ b.norm_sum_le_homogeneous_card (ψ s)) : a.labelled_configuration_relation b := by
  have hb' : ∀ x, b.T x = _ := hb
  refine FiniteVariableFamily.SiegelGeneratorStep.prime_degree_bounds_map_cast_int_matrix ⟨common_placement_of_maps a b φ ψ, fun x => ?_, fun x x' hx' hA => ?_⟩
  · simp_rw [ha x, hb', mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single (ψ s) (fun x' _ hx' => by rw [ite_eq_right hx', mul_zero]) (by simp),
      ite_eq_left rfl, prod_entries_eq_indicator hk]
    split_ifs <;> simp
  · obtain ⟨s, rfl⟩ := hb.exists_coordinate_representative hx'
    rw [eq_of_block_entries_ne_zero hk hA]
    exact hw s

theorem weighted_joint_law.ex_le_exp_mul (ha : weighted_joint_law a μ φ) (hb : weighted_joint_law b μ ψ)
    (hk : ∀ v, block_sum_compatible b ψ (a.y v) fun s => φ s v) {c : ℝ}
    (hw : ∀ s, a.norm_sum_le_homogeneous_card (φ s) ≤ b.norm_sum_le_homogeneous_card (ψ s) + c) (F : Flat) {G : ℝ} (hG : 0 < G) :
    a.ex F G ≤ Real.exp (c / G) * b.ex F G := by
  rw [← FiniteVariableFamily.ex_up_eq_int_cast F b c]
  exact (ha.prime_degree_bounds_map_cast_int_matrix (hb.up c) hk fun s => (hw s).trans_eq (up_apply b c _).symm).ex_le_exp_mul F hG

def product_family_section {S' : Type} (a b : FiniteVariableFamily) (φ : S → ∀ v, a.X v) (ψ : S' → ∀ v, b.X v) (s : S × S') :
    ∀ v, (a.mul b).X v :=
  Sum.rec (φ s.1) (ψ s.2)

theorem weighted_joint_law.mul {S' : Type} [Fintype S'] {ν : S' → ℚ} {ψ : S' → ∀ v, b.X v} (ha : weighted_joint_law a μ φ)
    (hb : weighted_joint_law b ν ψ) : weighted_joint_law (a.mul b) (fun s => μ s.1 * ν s.2) (product_family_section a b φ ψ) := by
  intro x
  refine (congrArg₂ (· * ·) (ha _) (hb _)).trans ?_
  rw [sum_mul_sum, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  have key : x = product_family_section a b φ ψ (s, t) ↔
      (fun v => x (.inl v)) = φ s ∧ (fun v => x (.inr v)) = ψ t :=
    ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => funext <| Sum.rec (congrFun h1) (congrFun h2)⟩
  split_ifs <;> first | rfl | (exfalso; tauto) | simp

theorem constant_weight_placement {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (M : Type) [Fintype M]
    (y : V → double_block_equiv) :
    weighted_joint_law (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover M y) (fun _ : M => 1) fun m _ => m := by
  refine weighted_joint_law_of_support (fun m m' h => congrFun h (Classical.arbitrary V))
    (fun m => ite_eq_left fun _ _ => rfl) fun x hx => ?_
  have : ∀ u v, x u = x v := by_contra fun h => hx (ite_eq_right h)
  exact ⟨x (Classical.arbitrary V), funext fun u => this _ _⟩

variable {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q]

open Classical in
def ext (a : FiniteVariableFamily) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (scaled_pair_sum : S → M) (q : Q → double_block_equiv) : FiniteVariableFamily where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ => M
  sum_index_eq := Sum.rec a.sum_index_eq fun _ => inferInstance
  T x := ∑ s, haveI := Classical.propDecidable (x = Sum.rec (φ s) fun _ => scaled_pair_sum s)
    if x = Sum.rec (φ s) (fun _ => scaled_pair_sum s) then μ s else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ => 0
  wei_121 := a.wei_121

def extended_configuration_point (a : FiniteVariableFamily) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (scaled_pair_sum : S → M) (q : Q → double_block_equiv) (s : S) :
    ∀ v, (ext a μ φ scaled_pair_sum q).X v := Sum.rec (φ s) fun _ => scaled_pair_sum s

theorem weighted_joint_law_ext (scaled_pair_sum : S → M) (q : Q → double_block_equiv) : weighted_joint_law (ext a μ φ scaled_pair_sum q) μ (extended_configuration_point a μ φ scaled_pair_sum q) :=
  fun _ => rfl

theorem scaled_pair_sum_norm_eq (scaled_pair_sum : S → M) (q : Q → double_block_equiv) (s : S) :
    (ext a μ φ scaled_pair_sum q).norm_sum_le_homogeneous_card (extended_configuration_point a μ φ scaled_pair_sum q s) = a.norm_sum_le_homogeneous_card (φ s) := by
  change ∑ v : a.V ⊕ Q, _ + a.wei_121 = _
  rw [Fintype.sum_sum_type]
  simp [FiniteVariableFamily.norm_sum_le_homogeneous_card, ext, extended_configuration_point]

theorem block_sum_compatible.ext {p : double_block_equiv} {N : Type} {l : S → N} (h : block_sum_compatible a φ p l) (scaled_pair_sum : S → M)
    (q : Q → double_block_equiv) :
    block_sum_compatible (ext a μ φ scaled_pair_sum q) (extended_configuration_point a μ φ scaled_pair_sum q) p l :=
  fun s s' hs => h s s' fun v wed_100 => hs (.inl v) wed_100

theorem extension_pair_sum_identity (scaled_pair_sum : S → M) (q : Q → double_block_equiv) (p : Q) :
    block_sum_compatible (ext a μ φ scaled_pair_sum q) (extended_configuration_point a μ φ scaled_pair_sum q) (q p) scaled_pair_sum :=
  fun _ _ hs => hs (.inr p) rfl

omit [Fintype S] in
theorem block_sum_coordinate (v : a.V) : block_sum_compatible a φ (a.y v) fun s => φ s v :=
  fun _ _ hs => hs v rfl

omit [Fintype S] in
theorem block_sum_compatible.mono {p : double_block_equiv} {N N' : Type} {l : S → N} {l' : S → N'} (h : block_sum_compatible a φ p l)
    (hl : ∀ s s', l s = l s' → l' s = l' s') : block_sum_compatible a φ p l' :=
  fun s s' hs => hl s s' (h s s' hs)

def extended_variable_assignment (a : FiniteVariableFamily) (φ : S → ∀ v, a.X v) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → double_block_equiv) (s : S) :
    ∀ v, (a.variable_condition_extend v₀ c q).X v := Sum.rec (φ s) fun _ => c (φ s v₀)

theorem weighted_joint_law.variable_condition_extend (h : weighted_joint_law a μ φ) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → double_block_equiv) :
    weighted_joint_law (a.variable_condition_extend v₀ c q) μ (extended_variable_assignment a φ v₀ c q) := by
  classical
  intro z
  dsimp only [FiniteVariableFamily.variable_condition_extend]
  split_ifs with hz
  · refine (h _).trans <| sum_congr rfl fun s _ =>
      if_congr ⟨fun e => funext fun v => ?_, fun e => ?_⟩ rfl rfl
    · cases v with
      | inl v => exact congrFun e v
      | inr p => rw [hz p]; exact congrArg c (congrFun e v₀)
    · subst e
      rfl
  · refine (sum_eq_zero fun s _ => ite_eq_right ?_).symm
    rintro rfl
    exact hz fun _ => rfl

omit [Fintype S] in
theorem extended_family_value (v₀ : a.V) (c : a.X v₀ → M) (q : Q → double_block_equiv) (s : S) :
    (a.variable_condition_extend v₀ c q).norm_sum_le_homogeneous_card (extended_variable_assignment a φ v₀ c q s) = a.norm_sum_le_homogeneous_card (φ s) := by
  change ∑ v : a.V ⊕ Q, _ + a.wei_121 = _
  rw [Fintype.sum_sum_type]
  simp [FiniteVariableFamily.norm_sum_le_homogeneous_card, FiniteVariableFamily.variable_condition_extend, extended_variable_assignment]

end Ari_102.FiniteConfigurations.FiniteBlockFamilies
