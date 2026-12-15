module

public import P.ExistsUniformWitnesses_M41636
public import P.ExistsBoundAfterMatrixMap_M03255
import P.ExtendedFamilyValue_M54139
import P.EvalSumElimEqAlgebraMapMul_M51933

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

open Classical in
def Moc_101.weightless_point_mass_sum (e : Moc_101 A) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)]
    (scaled_pair_sum : ∀ p, A → M p)
    (q : Q → double_block_equiv) : Moc_101 A where
  L := e.L ⊕ Q
  X := Sum.rec e.X M
  sum_index_eq := Sum.rec e.sum_index_eq inferInstance
  T ω z := if ∀ p, z (.inr p) = scaled_pair_sum p ω then e.T ω fun l => z (.inl l) else 0
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  wei_121 := e.wei_121

def Moc_101.valuation_transfer_compatible (e' e : Moc_101 A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Q → Type) (_ : ∀ p, Fintype (M p)) (scaled_pair_sum : ∀ p, A → M p)
      (q : Q → double_block_equiv),
    e'.labelled_configuration_relation (e.weightless_point_mass_sum M scaled_pair_sum q) ∧ ∀ p, ∃ (S : Set e.L) (r : ∀ l, e.X l → M p), q p ∈ convexHull ℝ
        (e.d '' S) ∧
      ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = scaled_pair_sum p ω

def Moc_101.local_transfer_comparison_2 (R : ℝ) (e' e : Moc_101 A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (q : Q → double_block_equiv), (∀ p, ‖q p‖ ≤ R) ∧ e'.labelled_configuration_relation (e.weightless_point_mass_sum (fun _ => Unit)
      (fun _ _ => ()) q)

namespace Moc_101
section tell
variable {A B : Type} {Q : Type} [Fintype Q] {M : Q → Type} [∀ p, Fintype (M p)]

private theorem scaled_pair_sum_factorization (e : Moc_101 A) (scaled_pair_sum : ∀ p, A → M p) (q : Q → double_block_equiv) (ω z) :
    (e.weightless_point_mass_sum M scaled_pair_sum q).T ω z = exists_bounded_eliminant_of_invariant_family (∀ p, z (.inr p) = scaled_pair_sum p ω) * e.T ω fun l => z (.inl l) :=
  ite_eq_indicator_mul _

private theorem norm_sum_restrict_left (e : Moc_101 A) (scaled_pair_sum : ∀ p, A → M p) (q : Q → double_block_equiv) (z) :
    (e.weightless_point_mass_sum M scaled_pair_sum q).norm_sum_le_homogeneous_card z = e.norm_sum_le_homogeneous_card fun l => z (.inl l) := by
  show ∑ l : e.L ⊕ Q, _ + _ = _
  rw [Fintype.sum_sum_type]
  simp [norm_sum_le_homogeneous_card, Moc_101.weightless_point_mass_sum]

private def variable_condition_extend (e : Moc_101 A) (scaled_pair_sum : ∀ p, A → M p) (q : Q → double_block_equiv) (ω : A) (y : ∀ l, e.X l) :
    ∀ l, (e.weightless_point_mass_sum M scaled_pair_sum q).X l := Sum.rec y fun p => scaled_pair_sum p ω

private theorem extended_family_value (e : Moc_101 A) (scaled_pair_sum : ∀ p, A → M p) (q : Q → double_block_equiv) (ω y) :
    (e.weightless_point_mass_sum M scaled_pair_sum q).norm_sum_le_homogeneous_card (variable_condition_extend e scaled_pair_sum q ω y) = e.norm_sum_le_homogeneous_card y :=
  norm_sum_restrict_left e scaled_pair_sum q _

private theorem polynomial_direction_condition_1.weightless_point_mass_sum {P : A → Type} [∀ ω, Fintype (P ω)] {e : Moc_101 A} {n c} (h : e.polynomial_direction_condition_1
    (P := P) n c)
    (scaled_pair_sum : ∀ p, A → M p) (q : Q → double_block_equiv) :
    (e.weightless_point_mass_sum M scaled_pair_sum q).polynomial_direction_condition_1 (fun ω y => variable_condition_extend e scaled_pair_sum q ω (n ω y)) c := by
  intro ω z
  refine (scaled_pair_sum_factorization e scaled_pair_sum q ω z).trans ((congrArg _ (h ω _)).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← mul_assoc, ← indicator_and]
  congr 1
  refine congrArg exists_bounded_eliminant_of_invariant_family (propext ⟨fun ⟨h₁, h₂⟩ => funext fun l => ?_, ?_⟩)
  · rcases l with l | p'
    exacts [congrFun h₂ l, h₁ p']
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

private theorem labelled_configuration_weighted_sum (e : Moc_101 A) (scaled_pair_sum : ∀ p, A → M p) (q : Q → double_block_equiv) : e.labelled_configuration_relation (e.weightless_point_mass_sum M scaled_pair_sum q) :=
  ((polynomial_direction_condition_1.self e).exists_column_choice_for_det_product ((polynomial_direction_condition_1.self e).weightless_point_mass_sum scaled_pair_sum q) (fun l _ _ _ _ h => h (.inl l) rfl)
    fun ω y => (extended_family_value e scaled_pair_sum q ω y).ge).prime_degree_bounds_map_cast_int_matrix fun l => .inr ⟨.inl l, rfl⟩

private theorem labelled_configuration_sum {Q' : Type} [Fintype Q'] {M' : Q' → Type} [∀ p, Fintype (M' p)]
    (e : Moc_101 A) (f : Moc_101 B)
    (scaled_pair_sum : ∀ p, A → M p) (q : Q → double_block_equiv) (extend_pair_index : ∀ p, B → M' p) (q' : Q' → double_block_equiv) {N : Q ⊕ Q' → Type}
        {_ : ∀ p, Fintype (N p)}
    (lb : ∀ p, A × B → N p) (h : ∀ p ω ω', lb (.inl p) ω = lb (.inl p) ω' → scaled_pair_sum p ω.1 = scaled_pair_sum p ω'.1)
    (h' : ∀ p ω ω', lb (.inr p) ω = lb (.inr p) ω' → extend_pair_index p ω.2 = extend_pair_index p ω'.2) :
    ((e.weightless_point_mass_sum M scaled_pair_sum q).mul (f.weightless_point_mass_sum M' extend_pair_index q')).labelled_configuration_relation ((e.mul f).weightless_point_mass_sum N lb (Sum.elim q q')) := by
  refine ((((polynomial_direction_condition_1.self e).weightless_point_mass_sum scaled_pair_sum q).mul ((polynomial_direction_condition_1.self f).weightless_point_mass_sum extend_pair_index q')).exists_column_choice_for_det_product
    (((polynomial_direction_condition_1.self e).mul (polynomial_direction_condition_1.self f)).weightless_point_mass_sum lb _) ?_ fun ω y => le_of_eq ?_).prime_degree_bounds_map_cast_int_matrix ?_
  · rintro ((l | p) | (l | p)) ω y ω' y' hd
    exacts [hd (.inl (.inl l)) rfl, h p ω ω' (hd (.inr (.inl p)) rfl), hd (.inl (.inr l)) rfl,
      h' p ω ω' (hd (.inr (.inr p)) rfl)]
  · simp only [pair_norm_sum, extended_family_value]
  · rintro ((l | p) | (l | p))
    exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr (.inl p), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩,
      .inr ⟨.inr (.inr p), rfl⟩]

private theorem labelled_configuration_sigma (a : ι → Moc_101 A) {Q : ι → Type} [∀ i, Fintype (Q i)]
    {M : ∀ i, Q i → Type}
    [∀ i p, Fintype (M i p)] (scaled_pair_sum : ∀ i p, A → M i p) (q : ∀ i, Q i → double_block_equiv) {N : (Σ i, Q i) → Type}
    [∀ p, Fintype (N p)] (lb : ∀ p, ι × A → N p)
    (h : ∀ i p ω ω', lb ⟨i, p⟩ ω = lb ⟨i, p⟩ ω' → ω.1 = i → ω'.1 = i ∧ scaled_pair_sum i p ω.2 = scaled_pair_sum i p ω'.2) :
    (eval_sum_elim_eq_algebra_map_mul fun i => (a i).weightless_point_mass_sum (M i) (scaled_pair_sum i) (q i)).labelled_configuration_relation ((eval_sum_elim_eq_algebra_map_mul a).weightless_point_mass_sum N lb fun p => q p.1 p.2) := by
  refine ((polynomial_direction_condition_1.eval_sum_elim_eq_algebra_map_mul fun i => (polynomial_direction_condition_1.self (a i)).weightless_point_mass_sum (scaled_pair_sum i) (q i)).exists_column_choice_for_det_product
    ((polynomial_direction_condition_1.eval_sum_elim_eq_algebra_map_mul fun i => polynomial_direction_condition_1.self (a i)).weightless_point_mass_sum lb _) ?_ fun ω y => le_of_eq ?_).prime_degree_bounds_map_cast_int_matrix ?_
  · let T i := (a i).weightless_point_mass_sum (M i) (scaled_pair_sum i) (q i)
    rintro (_ | ⟨j, l | p⟩) ⟨i, ω⟩ y ⟨i', ω'⟩ y' hd
    · exact hd (.inl none) rfl
    · have key i y ω : exists_map_of_aeval_eq_zero_iff T i (variable_condition_extend (a i) (scaled_pair_sum i) (q i) ω y) (some ⟨j, .inl l⟩) = exists_map_of_aeval_eq_zero_iff a i y (some
        ⟨j, l⟩) := by
        by_cases hj : j = i
        · subst hj
          exact (initial_term_some (a := T) _ (.inl l : (T j).L)).trans (initial_term_some _ l).symm
        · exact (tagged_coordinates_ne_zero (a := T) _ hj (.inl l : (T j).L)).trans (tagged_coordinates_ne_zero _ hj l).symm
      exact (key i y ω).trans ((hd (.inl (some ⟨j, l⟩)) rfl).trans (key i' y' ω').symm)
    · have he := hd (.inr ⟨j, p⟩) rfl
      by_cases hj : j = i
      · subst hj
        obtain ⟨rfl, h₂⟩ := h j p (j, ω) (i', ω') he rfl
        exact (initial_term_some (a := T) _ (.inr p : (T _).L)).trans ((congrArg some h₂).trans
          (initial_term_some (a := T) (variable_condition_extend (a _) (scaled_pair_sum _) (q _) _ y') (.inr p : (T _).L)).symm)
      · by_cases hj' : j = i'
        · exact absurd (h j p (i', ω') (i, ω) he.symm hj'.symm).1 (Ne.symm hj)
        · exact (tagged_coordinates_ne_zero (a := T) _ hj (.inr p : (T j).L)).trans (tagged_coordinates_ne_zero (a := T) _ hj' (.inr p :
            (T j).L)).symm
  · simp only [norm_initial_eq, extended_family_value]
  · rintro (_ | ⟨j, l | p⟩)
    exacts [.inl rfl, .inr ⟨.inl (some ⟨j, l⟩), rfl⟩, .inr ⟨.inr ⟨j, p⟩, rfl⟩]

private theorem exists_coordinate_recovery (e : Moc_101 A) {N : Type} [Nonempty N] (scaled_pair_sum : A → N) (S : Set e.L)
    (h : ∀ l ∈ S, ∃ r : e.X l → N, ∀ ω x, e.T ω x ≠ 0 → r (x l) = scaled_pair_sum ω) :
    ∃ r : ∀ l, e.X l → N, ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = scaled_pair_sum ω := by
  choose! r hr using h
  exact ⟨r, fun ω x hx l hl => hr l hl ω x hx⟩
end tell
end Moc_101

section
theorem Moc_101.labelled_configuration_relation.valuation_compatible_of_labelled {e e' : Moc_101 A} (h : e'.labelled_configuration_relation e) : e'.valuation_transfer_compatible e :=
  ⟨Empty, _, fun _ => Unit, _, fun _ _ => (), Empty.elim, h.trans (Moc_101.labelled_configuration_weighted_sum e _ _), nofun⟩
theorem Moc_101.labelled_configuration_relation.local_transfer_comparison_1 {e e' : Moc_101 A} (h : e'.labelled_configuration_relation e) (R : ℝ) : e'.local_transfer_comparison_2 R e :=
  ⟨Empty, _, Empty.elim, nofun, h.trans (Moc_101.labelled_configuration_weighted_sum e _ _)⟩
theorem Moc_101.valuation_transfer_compatible.up {e e' : Moc_101 A} (h : e'.valuation_transfer_compatible e) (c : ℝ) : (e'.up c).valuation_transfer_compatible (e.up c) :=
  let ⟨Q, _, M, _, scaled_pair_sum, q, hi, hp⟩ := h
  ⟨Q, _, M, _, scaled_pair_sum, q, hi.up le_rfl, hp⟩
theorem Moc_101.local_transfer_comparison_2.up {R : ℝ} {e e' : Moc_101 A} (h : e'.local_transfer_comparison_2 R e) (c : ℝ) : (e'.up c).local_transfer_comparison_2 R
    (e.up c) :=
  let ⟨Q, _, q, hq, hi⟩ := h
  ⟨Q, _, q, hq, hi.up le_rfl⟩
theorem Moc_101.valuation_transfer_compatible.mul {e e' : Moc_101 A} {f f' : Moc_101 B} (h : e'.valuation_transfer_compatible e) (h' : f'.valuation_transfer_compatible f) :
    (e'.mul f').valuation_transfer_compatible (e.mul f) := by
  obtain ⟨Q, _, M, _, scaled_pair_sum, q, hi, hp⟩ := h
  obtain ⟨Q', _, M', _, extend_pair_index, q', hi', hp'⟩ := h'
  let lb : ∀ p : Q ⊕ Q', A × B → Sum.elim (fun p => Option (M p)) (fun p => Option (M' p)) p :=
    fun p => match p with
    | .inl p => fun ω => some (scaled_pair_sum p ω.1)
    | .inr p => fun ω => some (extend_pair_index p ω.2)
  refine ⟨Q ⊕ Q', _, _, fun p => by cases p <;> exact inferInstanceAs (Fintype (Option _)), lb,
    Sum.elim q q',
    (hi.mul hi').trans (Moc_101.labelled_configuration_sum e f scaled_pair_sum q extend_pair_index q' lb (fun _ _ _ h => Option.some.inj h)
      fun _ _ _ h => Option.some.inj h), ?_⟩
  rintro (p | p)
  · obtain ⟨S, r, hq, hr⟩ := hp p
    refine ⟨Sum.inl '' S, fun l => match l with
        | .inl l => fun x => some (r l x)
        | .inr _ => fun _ => none,
      by convert hq using 2 <;> first | exact Set.image_image _ _ _ | rfl, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr ω.1 _ (left_ne_zero_of_mul hx) l hl)
  · obtain ⟨S, r, hq, hr⟩ := hp' p
    refine ⟨Sum.inr '' S, fun l => match l with
        | .inl _ => fun _ => none
        | .inr l => fun x => some (r l x),
      by convert hq using 2 <;> first | exact Set.image_image _ _ _ | rfl, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr ω.2 _ (right_ne_zero_of_mul hx) l hl)
theorem Moc_101.local_transfer_comparison_2.mul {R : ℝ} {e e' : Moc_101 A} {f f' : Moc_101 B} (h : e'.local_transfer_comparison_2 R e)
    (h' : f'.local_transfer_comparison_2 R f) :
    (e'.mul f').local_transfer_comparison_2 R (e.mul f) := by
  obtain ⟨Q, _, q, hq, hi⟩ := h
  obtain ⟨Q', _, q', hq', hi'⟩ := h'
  exact ⟨Q ⊕ Q', _, Sum.elim q q', Sum.rec hq hq', (hi.mul hi').trans
    (Moc_101.labelled_configuration_sum e f _ q _ q' (N := fun _ => Unit) (fun _ _ => ())
        (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)⟩

open Classical in
private theorem Moc_101.valuation_transfer_compatible_of_comparison {a a' : ι → Moc_101 A} (h : ∀ i, (a' i).valuation_transfer_compatible (a i)) : (eval_sum_elim_eq_algebra_map_mul a').valuation_transfer_compatible
    (eval_sum_elim_eq_algebra_map_mul a) := by
  choose Q jet_eval M weighted_polynomial_value scaled_pair_sum q hi hp using h
  let lb : ∀ p : Σ i, Q i, ι × A → Option (M p.1 p.2) :=
    fun p ω => if ω.1 = p.1 then some (scaled_pair_sum p.1 p.2 ω.2) else none
  refine ⟨Σ i, Q i, inferInstance, _, inferInstance, lb, fun p => q p.1 p.2,
    (Moc_101.labelled_configuration_congr hi).trans (Moc_101.labelled_configuration_sigma a scaled_pair_sum q lb fun i p ω ω' he hω => ?_), ?_⟩
  · by_cases h' : ω'.1 = i <;> simp_all [lb]
  rintro ⟨i, p⟩
  obtain ⟨S, r, hq, hr⟩ := hp i p
  obtain ⟨r', hr'⟩ := Moc_101.exists_coordinate_recovery (eval_sum_elim_eq_algebra_map_mul a) (lb ⟨i, p⟩) ((fun l => some ⟨i, l⟩) '' S) <| by
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨fun o => o.map (r l), ?_⟩
    rintro ⟨j, ω⟩ x hx
    obtain ⟨y, rfl⟩ := Moc_101.exists_embedding_of_subset hx
    by_cases hj : j = i
    · subst hj
      simp only [lb, ite_true, Moc_101.initial_term_some]
      exact congrArg some (hr ω y (by rwa [Moc_101.block_tensor_apply_embedding] at hx) l hl)
    · simp [lb, hj, Moc_101.tagged_coordinates_ne_zero _ (Ne.symm hj)]
  exact ⟨_, r', by convert hq using 2; exact Set.image_image _ _ _, hr'⟩
end

private theorem matrix_relation_ex_eq_zero [IsEmpty A] (s G : ℝ) (t : Moc_101 B) (u : Moc_101 A) (k : B → A → ℚ) :
    (matrix_relation_of_modular_compatibility s t u k).ex F G = 0 :=
  FiniteVariableFamily.ex_eq_zero_of_parameter_zero F G (funext fun _ => by simp [matrix_relation_of_modular_compatibility])

section link
variable {F} {s G : ℝ} (hG : 0 < G) (t : Moc_101 B) (u : Moc_101 A) (k : B → A → ℚ)
include hG

private theorem witt_lift_bound_of_support {M Q : Type} [Fintype M] [Fintype Q] (scaled_pair_sum : A → M) (q : Q → double_block_equiv)
    {S : Set u.L}
    {l₀ : u.L} (h₀ : l₀ ∈ S) (r : ∀ l, u.X l → M) (hr : ∀ ω x, u.T ω x ≠ 0 → ∀ l ∈ S, r l
        (x l) = scaled_pair_sum ω) {δ : ℝ}
    (hδ : witt_lift_binary_variable_weight (u.d '' S ∪ Set.range q) ≤ witt_lift_binary_variable_weight (u.d '' S) + δ) :
    (matrix_relation_of_modular_compatibility s t (u.weightless_point_mass_sum (fun _ => M) (fun _ => scaled_pair_sum) q) k).ex F G ≤
      (matrix_relation_of_modular_compatibility s t u k).ex F G * Real.exp (δ * Real.log (Fintype.card M) / G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨h_loc_16306⟩⟩
  · rw [matrix_relation_ex_eq_zero]
    exact mul_nonneg (FiniteVariableFamily.ex_nonneg F G _) (Real.exp_pos _).le
  set a := matrix_relation_of_modular_compatibility s t u k
  let S' : Finset a.V := Finset.univ.filter fun v => ∃ l ∈ S, v = .inr l
  let c : ∀ v, a.X v → M := fun v => match v with
    | .inl _ => fun _ => scaled_pair_sum h_loc_16306
    | .inr l => r l
  have hc : a.variable_family_compatibility S' c := fun x hx => by
    obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
    have key v (wed_100 : v ∈ S') : c v (x v) = scaled_pair_sum α := by
      obtain ⟨l, hl, rfl⟩ := (Finset.mem_filter.1 wed_100).2
      exact hr α _ (right_ne_zero_of_mul hα) l hl
    exact fun v wed_100 w hw => (key v wed_100).trans (key w hw).symm
  have h_loc_2541 : (matrix_relation_of_modular_compatibility s t (u.weightless_point_mass_sum (fun _ => M) (fun _ => scaled_pair_sum) q) k).labelled_configuration_relation (a.variable_condition_extend (.inr l₀) (c
      (.inr l₀)) q) := by
    refine FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization (fun v => match v with
        | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr p => .inr (.inr p))
      (by rintro ((l | l) | p) <;> rfl) (fun _ _ => 1)
      (fun v => match v with
        | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_)
      fun z _ => le_of_eq ?_
    · simp only [FiniteVariableFamily.variable_condition_extend, a, matrix_relation_of_modular_compatibility, Moc_101.weightless_point_mass_sum, id, Finset.prod_const_one, one_mul, ite_eq_indicator_mul,
        Finset.mul_sum]
      have key (P P' : Prop) (b Y : ℚ) (h : Y ≠ 0 → (P ↔ P')) :
          b * (exists_bounded_eliminant_of_invariant_family P * Y) = exists_bounded_eliminant_of_invariant_family P' * (b * Y) := by
        by_cases hY : Y = 0
        · simp [hY]
        · rw [propext (h hY)]; ring
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => key _ _ _ _ fun hu =>
          ?_
      have := hr α _ hu l₀ h₀
      exact ⟨fun h p => (h p).trans this.symm, fun h p => (h p).trans this⟩
    · refine ((sum_transfer_norm_eq_add s t _ k z).trans (congrArg _ (Moc_101.norm_sum_restrict_left u _ q _))).trans ?_
      refine Eq.trans ?_ (FiniteVariableFamily.extended_family_value a (.inr l₀) (c (.inr l₀)) q _).symm
      exact Eq.symm (sum_transfer_norm_eq_add s t u k _)
  have hrange : Set.range (fun v : S' => a.y v) = u.d '' S := by
    ext
    constructor
    · rintro ⟨⟨v, wed_100⟩, rfl⟩
      obtain ⟨l, hl, rfl⟩ := (Finset.mem_filter.1 wed_100).2
      exact ⟨l, hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨⟨.inr l, Finset.mem_filter.2 ⟨Finset.mem_univ _, l, hl, rfl⟩⟩, rfl⟩
  refine (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F h_loc_2541 hG).trans ((FiniteVariableFamily.extension_cost_le F a S' c hc
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, l₀, h₀, rfl⟩) q hG).trans ?_)
  gcongr
  · exact FiniteVariableFamily.ex_nonneg F G a
  rw [half_support_integral_eq_range, half_support_integral_eq_range, Set.Sum.elim_range, hrange]
  linarith

private theorem matrix_relation_ex_mono {u' : Moc_101 A} (h : u'.valuation_transfer_compatible u) : (matrix_relation_of_modular_compatibility s t u' k).ex F G ≤
    (matrix_relation_of_modular_compatibility s t u k).ex F G := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨h_loc_16306⟩⟩
  · rw [matrix_relation_ex_eq_zero]
    exact FiniteVariableFamily.ex_nonneg F G _
  obtain ⟨Q, _, M, _, scaled_pair_sum, q, hi, hp⟩ := h
  refine (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (modular_configuration_relation (Moc_101.labelled_configuration_relation.exists_root_reflection_matrix t) hi k) hG).trans ?_
  let number_field_log_bound : Finset Q → ∀ p, A → M p := fun D => D.piecewise scaled_pair_sum fun p _ => scaled_pair_sum p h_loc_16306
  suffices ∀ D, (matrix_relation_of_modular_compatibility s t (u.weightless_point_mass_sum M (number_field_log_bound D) q) k).ex F G ≤ (matrix_relation_of_modular_compatibility s t u k).ex F G by
    simpa [number_field_log_bound] using this Finset.univ
  intro D
  induction D using Finset.induction_on with
  | empty =>
    refine FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (FiniteVariableFamily.SiegelGeneratorStep.prime_degree_bounds_map_cast_int_matrix (pair_step_of_loc (Moc_101.Loc.exists_root_reflection_matrix t) ?_ k)) hG
    refine ((Moc_101.polynomial_direction_condition_1.self u).weightless_point_mass_sum _ q).exists_column_choice_for_det_product (Moc_101.polynomial_direction_condition_1.self u) (fun l ω y ω' y' hd => ?_)
      fun ω y => (Moc_101.extended_family_value u _ q ω y).le
    rcases l with l | p
    · exact hd l rfl
    · show number_field_log_bound ∅ p ω = number_field_log_bound ∅ p ω'
      simp [number_field_log_bound]
  | @insert p D h_loc_2611 ih =>
    obtain ⟨S, r, hq, hr⟩ := hp p
    obtain ⟨l₀, h₀⟩ := (convexHull_nonempty_iff.1 ⟨_, hq⟩).of_image
    have : Nonempty (M p) := ⟨scaled_pair_sum p h_loc_16306⟩
    obtain ⟨r', hr'⟩ := Moc_101.exists_coordinate_recovery (u.weightless_point_mass_sum M (number_field_log_bound D) q) (scaled_pair_sum p) (Sum.inl '' S) <| by
      rintro _ ⟨l, hl, rfl⟩
      exact ⟨r l, fun ω x hx => hr ω (fun l => x (.inl l))
        (fun h0 => hx ((Moc_101.scaled_pair_sum_factorization u _ q ω x).trans (by rw [h0, mul_zero]))) l hl⟩
    have hK : Bornology.IsBounded (u.d '' S) := (S.toFinite.image _).isBounded
    have hδ : witt_lift_binary_variable_weight (u.d '' S ∪ Set.range fun _ : Unit => q p) ≤ witt_lift_binary_variable_weight (u.d '' S) + 0 := by
      rw [add_zero, ← width_convex_hull hK]
      exact bounded_set_bound_mono (Set.union_subset (subset_convexHull ℝ _) (Set.range_subset_iff.2 fun _ => hq))
        (isBounded_convexHull.2 hK)
    have step := witt_lift_bound_of_support (F := F) (s := s) hG t (u.weightless_point_mass_sum M (number_field_log_bound D) q) k (scaled_pair_sum p)
        (fun _ : Unit => q p) (S := Sum.inl '' S)
      ⟨l₀, h₀, rfl⟩ r' hr' (δ := 0) (by convert hδ using 4 <;> exact Set.image_image _ _ _)
    simp only [zero_mul, zero_div, Real.exp_zero, mul_one] at step
    refine (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (FiniteVariableFamily.SiegelGeneratorStep.prime_degree_bounds_map_cast_int_matrix (pair_step_of_loc (Moc_101.Loc.exists_root_reflection_matrix t) ?_ k)) hG).trans (step.trans ih)
    refine ((Moc_101.polynomial_direction_condition_1.self u).weightless_point_mass_sum _ q).exists_column_choice_for_det_product (((Moc_101.polynomial_direction_condition_1.self u).weightless_point_mass_sum _ q).weightless_point_mass_sum _ _)
      (fun l ω y ω' y' hd => ?_) fun ω y => le_of_eq (by simp only [Moc_101.extended_family_value])
    rcases l with l | p'
    · exact hd (.inl (.inl l)) rfl
    · show number_field_log_bound (insert p D) p' ω = number_field_log_bound (insert p D) p' ω'
      by_cases hp' : p' = p
      · subst hp'
        have h₁ : scaled_pair_sum p' ω = scaled_pair_sum p' ω' := hd (.inr ()) rfl
        simpa [number_field_log_bound] using h₁
      · have h₁ : number_field_log_bound D p' ω = number_field_log_bound D p' ω' := hd (.inl (.inr p')) rfl
        simpa [number_field_log_bound, Finset.piecewise, hp'] using h₁

private theorem valuation_transfer_ex_le_exp {R : ℝ} (hR : 0 ≤ R) {a a' : ι → Moc_101 A} (h : ∀ i, (a' i).local_transfer_comparison_2 R
    (a i))
    (k : B → ι × A → ℚ) : (matrix_relation_of_modular_compatibility s t (Moc_101.eval_sum_elim_eq_algebra_map_mul a') k).ex F G ≤
      (matrix_relation_of_modular_compatibility s t (Moc_101.eval_sum_elim_eq_algebra_map_mul a) k).ex F G * Real.exp (7 * R * Real.log (Fintype.card ι) / G) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [matrix_relation_ex_eq_zero]
    exact mul_nonneg (FiniteVariableFamily.ex_nonneg F G _) (Real.exp_pos _).le
  choose Q jet_eval q hq hi using h
  have h_loc_2541 : (Moc_101.eval_sum_elim_eq_algebra_map_mul a').labelled_configuration_relation
      ((Moc_101.eval_sum_elim_eq_algebra_map_mul a).weightless_point_mass_sum (fun _ : (Σ i, Q i) => ι) (fun _ => Prod.fst) fun p => q p.1 p.2) :=
    (Moc_101.labelled_configuration_congr hi).trans (Moc_101.labelled_configuration_sigma a (M := fun _ _ => Unit) (fun _ _ _ => ()) q
        (fun _ => Prod.fst)
      fun _ _ _ _ he hω => ⟨he.symm.trans hω, rfl⟩)
  refine (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (modular_configuration_relation (Moc_101.labelled_configuration_relation.exists_root_reflection_matrix t) h_loc_2541 k) hG).trans ?_
  let r : ∀ o, (Moc_101.eval_sum_elim_eq_algebra_map_mul a).X o → ι := fun o => match o with
    | none => id
    | some _ => fun _ => i₀
  refine witt_lift_bound_of_support hG t (Moc_101.eval_sum_elim_eq_algebra_map_mul a) k Prod.fst _ (Set.mem_singleton none) r
    (fun ω x hx o ho => by
      rw [Set.mem_singleton_iff.1 ho]; exact not_not.1 fun eva_108 => hx (Moc_101.configuration_zero_of_label_ne eva_108)) ?_
  have key : witt_lift_binary_variable_weight ({0} ∪ Set.range fun p : (Σ i, Q i) => q p.1 p.2) ≤ witt_lift_binary_variable_weight ({0} : Set double_block_equiv) + 7 * R := by
    rw [singleton_content_eq_zero, zero_add]
    refine (width_le_add_pi_mul (K' := {(0 : double_block_equiv)}) Bornology.isBounded_singleton hR
      fun p hp => ⟨0, rfl, ?_⟩).trans ?_
    · rcases hp with rfl | ⟨⟨i, p⟩, rfl⟩ <;> simp [hR, hq]
    · rw [singleton_content_eq_zero, zero_add]
      nlinarith [Real.pi_le_four]
  convert key using 3 <;> exact Set.image_singleton
end link

theorem exponent_le_of_linear_tests {s G : ℝ} (hG : 0 < G) {b b' : κ → Moc_101 A} {a a' : ι → Moc_101 A} (hb : ∀ k,
    (b' k).valuation_transfer_compatible (b k))
    (ha : ∀ i, (a' i).valuation_transfer_compatible (a i)) (m : Matrix κ ι ℚ) : (homogeneous_zero_of_linear_tests s b' a' m).ex F G ≤
        (homogeneous_zero_of_linear_tests s b a m).ex F G := by
  unfold homogeneous_zero_of_linear_tests
  rw [FiniteVariableFamily.ex_up_eq_int_cast, FiniteVariableFamily.ex_up_eq_int_cast]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (matrix_relation_ex_mono hG _ _ _ (Moc_101.valuation_transfer_compatible_of_comparison ha)).trans ?_
  rw [matrix_pairing_swap F G s, matrix_pairing_swap F G s (Moc_101.eval_sum_elim_eq_algebra_map_mul b)]
  exact matrix_relation_ex_mono hG _ _ _ (Moc_101.valuation_transfer_compatible_of_comparison hb)

theorem homogeneous_test_ex_mono {s G R : ℝ} (hG : 0 < G) (hR : 0 ≤ R) {b b' : κ → Moc_101 A} {a a' : ι → Moc_101 A}
    (hb : ∀ k, (b' k).local_transfer_comparison_2 R (b k)) (ha : ∀ i, (a' i).local_transfer_comparison_2 R (a i)) (m : Matrix κ ι ℚ) :
    (homogeneous_zero_of_linear_tests s b' a' m).ex F G ≤ (homogeneous_zero_of_linear_tests s b a m).ex F G *
      Real.exp (7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ)) / G) := by
  unfold homogeneous_zero_of_linear_tests
  rw [FiniteVariableFamily.ex_up_eq_int_cast, FiniteVariableFamily.ex_up_eq_int_cast, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [mul_add, add_div, Real.exp_add]
  refine (valuation_transfer_ex_le_exp hG _ hR ha _).trans ?_
  rw [matrix_pairing_swap F G s, matrix_pairing_swap F G s (Moc_101.eval_sum_elim_eq_algebra_map_mul b), mul_comm (Real.exp _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (valuation_transfer_ex_le_exp hG _ hR hb _) (Real.exp_pos _).le

variable {I : Finset indexed_three_by_three_matrix} {j : ℕ} {x : configuration_space indexed_three_by_three_matrix} {E E' : Finset ℝ}

private def transfer_coordinate_family (x : configuration_space indexed_three_by_three_matrix) (E : Finset ℝ) (ω : CMFieldProperties_1 I j) : ∀ l, (configuration_transfer I j x E).X l :=
  Option.rec ω fun e => ω.scaled_pair_sum (x e)

private theorem configuration_direction_one (x : configuration_space indexed_three_by_three_matrix) (E : Finset ℝ) :
    (configuration_transfer I j x E).polynomial_direction_condition_1 (fun ω (_ : Unit) => transfer_coordinate_family x E ω) fun _ _ => 1 := by
  intro ω z
  rw [Fintype.sum_unique, mul_one]
  refine (ite_eq_indicator_mul 1).trans ((mul_one _).trans (congrArg exists_bounded_eliminant_of_invariant_family (propext ⟨fun
      ⟨h₁, h₂⟩ => funext fun o => ?_, ?_⟩)))
  · rcases o with _ | e
    exacts [h₁, h₂ e]
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

private theorem transfer_statistic_eq_neg (z) : (configuration_transfer I j x E).norm_sum_le_homogeneous_card z = -configuration_statistic x I j := by
  simp [Moc_101.norm_sum_le_homogeneous_card, configuration_transfer]

theorem configuration_transfer_labelled (h : E ⊆ E') : (configuration_transfer I j x E).labelled_configuration_relation (configuration_transfer I j x E') := by
  refine ((configuration_direction_one x E).exists_column_choice_for_det_product (configuration_direction_one x E') ?_ fun _ _ => (transfer_statistic_eq_neg _).trans_le
      (transfer_statistic_eq_neg _).ge).prime_degree_bounds_map_cast_int_matrix ?_
  · rintro (_ | e) ω _ ω' _ hd
    exacts [hd none rfl, hd (some ⟨e, h e.2⟩) rfl]
  · rintro (_ | e)
    exacts [.inl rfl, .inr ⟨some ⟨e, h e.2⟩, rfl⟩]

private theorem value_eq_top (hx : x.EventualResidueModel) (hE : configuration_level_condition x E) {t : ℝ} (ht : 0 < t)
    (h : ∀ e ∈ E, e < t) :
    x t = ⊤ := by
  obtain ⟨_, hI⟩ := hx
  obtain ⟨T, hT⟩ := hI.high
  rcases le_total t T with h₁ | h₁
  · exact (hE.2 t T ht h₁ fun e he => .inl (h e he)).trans hT
  · exact top_le_iff.1 (hT ▸ hI.mono h₁)

theorem exists_compatible_configuration_transfer (hx : x.EventualResidueModel) (hE : configuration_level_condition x E) (hle_121 : ∀ e ∈ E', 0 < e) {R : ℝ}
    (hR : ∀ e ∈ E', e * det_scaled_evaluations_eq_smul j ≤ R) :
    ∃ e, (configuration_transfer I j x E').local_transfer_comparison_2 R e ∧ e.valuation_transfer_compatible (configuration_transfer I j x E) := by
  let Q := {t : E' // ∃ e ∈ E, (t : ℝ) ≤ e}
  let _ : Fintype Q := Fintype.ofFinite Q
  let pl : ℝ → double_block_equiv := fun t => !₂[t * det_scaled_evaluations_eq_smul j, 0]
  have hw : 0 ≤ det_scaled_evaluations_eq_smul j := Real.sqrt_nonneg _
  refine ⟨(configuration_transfer I j x E).weightless_point_mass_sum (fun _ : Q => AdmissibleSequenceBounds I j) (fun t ω => ω.scaled_pair_sum (x t.1)) fun t => pl t.1,
    ⟨E', inferInstance, fun t => pl t, fun t => ?_, ?_⟩, Q, inferInstance, _, inferInstance, _, _,
        Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _, ?_⟩
  · have ht := (hle_121 t t.2).le
    simpa [pl, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_nonneg ht,
      abs_of_nonneg hw] using hR t t.2
  · refine (((configuration_direction_one x E').exists_column_choice_for_det_product (((configuration_direction_one x E).weightless_point_mass_sum _ _).weightless_point_mass_sum _ _) ?_
      fun ω _ => le_of_eq (by simp only [Moc_101.extended_family_value, transfer_statistic_eq_neg])).prime_degree_bounds_map_cast_int_matrix ?_)
    · rintro (_ | ⟨t, ht⟩) ω _ ω' _ hd
      · exact hd (.inl (.inl none)) rfl
      · by_cases hb : ∃ e ∈ E, t ≤ e
        · exact hd (.inl (.inr ⟨⟨t, ht⟩, hb⟩)) rfl
        · push Not at hb
          show ω.scaled_pair_sum (x t) = ω'.scaled_pair_sum (x t)
          rw [value_eq_top hx hE (hle_121 t ht) hb]
          funext i
          simp [CMFieldProperties_1.scaled_pair_sum, exists_multiple_of_eigenvalue_mem]
    · rintro (_ | t)
      exacts [.inl rfl, .inr ⟨.inr t, rfl⟩]
  · rintro ⟨⟨t, ht⟩, hb⟩
    have eva_108 : (E.filter fun e => t ≤ e).Nonempty :=
      let ⟨e, he, hte⟩ := hb
      ⟨e, Finset.mem_filter.2 ⟨he, hte⟩⟩
    obtain ⟨he₀, h_arg_5946⟩ := Finset.mem_filter.1 (Finset.min'_mem _ eva_108)
    set e₀ := (E.filter fun e => t ≤ e).min' eva_108
    have exc_101 : 0 < t := hle_121 t ht
    have hxe : x t = x e₀ := hE.2 t e₀ exc_101 h_arg_5946 fun e he =>
      (lt_or_ge e t).imp_right fun hte => Finset.min'_le _ e (Finset.mem_filter.2 ⟨he, hte⟩)
    refine ⟨{none, some ⟨e₀, he₀⟩}, fun o => match o with
      | none => fun ω => ω.scaled_pair_sum (x t)
      | some _ => id, ?_, ?_⟩
    · have hs := subset_convexHull ℝ ((configuration_transfer I j x E).d '' {none, some ⟨e₀, he₀⟩})
      convert (convex_convexHull ℝ _).smul_mem_of_zero_mem (hs ⟨none, Or.inl rfl, rfl⟩)
        (hs ⟨some ⟨e₀, he₀⟩, Or.inr rfl, rfl⟩)
        ⟨div_nonneg exc_101.le (exc_101.trans_le h_arg_5946).le, div_le_one_of_le₀ h_arg_5946
            (exc_101.trans_le h_arg_5946).le⟩ using 1
      ext i
      fin_cases i <;> simp [pl, configuration_transfer]
      rw [div_mul_eq_mul_div, eq_div_iff (exc_101.trans_le h_arg_5946).ne']
      ring
    · rintro ω z hz o (rfl | rfl) <;> simp_all [configuration_transfer]

end Ari_102.FiniteConfigurations
