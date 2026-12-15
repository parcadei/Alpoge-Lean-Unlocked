module

public import P.IsAlgebraicOfMemAdjoin_M49428
public import P.TendstoUltrafilterOfBounded_M95557

@[expose] public section

open Filter Topology
noncomputable section
namespace Ari_102.NaturalDensity
open Con_101
universe u

variable {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteValuedLattice (L i)]

def SquareCornerBounds (a b : ∀ i, L i) : Prop := Tendsto (fun i => is_term_conditional_prod (a i) (b i)) 𝒰 (𝓝 0)

variable {𝒰 L}

theorem SquareCornerBounds.hei_100 {a b : ∀ i, L i} {f : I → ℝ} (hf : Tendsto f 𝒰 (𝓝 0)) (h : ∀ i, is_term_conditional_prod (a i) (b i) ≤ f i) :
    SquareCornerBounds 𝒰 L a b := squeeze_zero (fun _ => controlled_product_nonneg_1 ..) h hf

theorem SquareCornerBounds.corner_bounds_of_eventually_eq {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : SquareCornerBounds 𝒰 L a b :=
  tendsto_const_nhds.congr' (h.mono fun i hi => by simp only [hi, controlled_product_self])

theorem SquareCornerBounds.symm {a b : ∀ i, L i} (h : SquareCornerBounds 𝒰 L a b) : SquareCornerBounds 𝒰 L b a := .hei_100 h fun _ => (controlled_product_with_indicator_comm ..).le

theorem SquareCornerBounds.trans {a b c : ∀ i, L i} (h : SquareCornerBounds 𝒰 L a b) (h' : SquareCornerBounds 𝒰 L b c) : SquareCornerBounds 𝒰 L a c :=
  .hei_100 (by simpa using Tendsto.add h h') fun i => symm_rel_triangle _ (b i) _

theorem SquareCornerBounds.ana_100 {a a' b b' : ∀ i, L i} (h : SquareCornerBounds 𝒰 L a a') (h' : SquareCornerBounds 𝒰 L b b') : SquareCornerBounds 𝒰 L (a ⊔ b) (a' ⊔ b') := by
  have h₁ : SquareCornerBounds 𝒰 L (a ⊔ b) (a' ⊔ b) := .hei_100 h fun _ => join_contraction ..
  have h₂ : SquareCornerBounds 𝒰 L (b ⊔ a') (b' ⊔ a') := .hei_100 h' fun _ => join_contraction ..
  rw [sup_comm b, sup_comm b'] at h₂
  exact h₁.trans h₂

theorem SquareCornerBounds.log_quadratic_bound {a a' b b' : ∀ i, L i} (h : SquareCornerBounds 𝒰 L a a') (h' : SquareCornerBounds 𝒰 L b b') : SquareCornerBounds 𝒰 L (a ⊓ b) (a' ⊓ b') := by
  have h₁ : SquareCornerBounds 𝒰 L (a ⊓ b) (a' ⊓ b) := .hei_100 h fun _ => controlled_product_inf_le_1 ..
  have h₂ : SquareCornerBounds 𝒰 L (b ⊓ a') (b' ⊓ a') := .hei_100 h' fun _ => controlled_product_inf_le_1 ..
  rw [inf_comm b, inf_comm b'] at h₂
  exact h₁.trans h₂

variable (𝒰 L)

def ultrafilter_setoid : Setoid (∀ i, L i) := ⟨SquareCornerBounds 𝒰 L, fun _ => .corner_bounds_of_eventually_eq (.of_forall fun _ => rfl), .symm, .trans⟩

def theta_transform_condition : Type u := Quotient (ultrafilter_setoid 𝒰 L)

variable {L}

def theta_transform_condition.mk (a : ∀ i, L i) : theta_transform_condition 𝒰 L := Quotient.mk (ultrafilter_setoid 𝒰 L) a

variable {𝒰}

theorem theta_transform_condition.mk_surjective_2 : Function.Surjective (theta_transform_condition.mk 𝒰 (L := L)) := Quotient.mk_surjective

theorem theta_transform_condition.conjugate_period_lattice_of_compatible_1 {a b : ∀ i, L i} : theta_transform_condition.mk 𝒰 a = theta_transform_condition.mk 𝒰 b ↔ SquareCornerBounds 𝒰 L a b := Quotient.eq

instance : Max (theta_transform_condition 𝒰 L) := ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h _ _ h' => SquareCornerBounds.ana_100 h h'⟩
instance : Min (theta_transform_condition 𝒰 L) := ⟨Quotient.map₂ (· ⊓ ·) fun _ _ h _ _ h' => SquareCornerBounds.log_quadratic_bound h h'⟩

theorem theta_transform_condition.mk_sup_1 (a b : ∀ i, L i) : theta_transform_condition.mk 𝒰 (a ⊔ b) = theta_transform_condition.mk 𝒰 a ⊔ theta_transform_condition.mk 𝒰 b := rfl
theorem theta_transform_condition.mk_inf_1 (a b : ∀ i, L i) : theta_transform_condition.mk 𝒰 (a ⊓ b) = theta_transform_condition.mk 𝒰 a ⊓ theta_transform_condition.mk 𝒰 b := rfl

instance : Lattice (theta_transform_condition 𝒰 L) :=
  Lattice.mk'
    (theta_transform_condition.mk_surjective_2.forall₂.2 fun a b => congrArg (theta_transform_condition.mk 𝒰) (sup_comm a b))
    (theta_transform_condition.mk_surjective_2.forall₃.2 fun a b c => congrArg (theta_transform_condition.mk 𝒰) (sup_assoc a b c))
    (theta_transform_condition.mk_surjective_2.forall₂.2 fun a b => congrArg (theta_transform_condition.mk 𝒰) (inf_comm a b))
    (theta_transform_condition.mk_surjective_2.forall₃.2 fun a b c => congrArg (theta_transform_condition.mk 𝒰) (inf_assoc a b c))
    (theta_transform_condition.mk_surjective_2.forall₂.2 fun _ _ => congrArg (theta_transform_condition.mk 𝒰) sup_inf_self)
    (theta_transform_condition.mk_surjective_2.forall₂.2 fun _ _ => congrArg (theta_transform_condition.mk 𝒰) inf_sup_self)

variable (𝒰 L) in
def theta_transform_condition.exists_multiple_of_eigenvalue_mem : LatticeHom (∀ i, L i) (theta_transform_condition 𝒰 L) := ⟨⟨theta_transform_condition.mk 𝒰, theta_transform_condition.mk_sup_1⟩, theta_transform_condition.mk_inf_1⟩

theorem theta_transform_condition.monotone_quotient_map : Monotone (theta_transform_condition.mk 𝒰 (L := L)) := OrderHomClass.mono (theta_transform_condition.exists_multiple_of_eigenvalue_mem 𝒰 L)

theorem theta_transform_condition.quotient_le_of_pointwise_le {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i ≤ b i) :
    theta_transform_condition.mk 𝒰 a ≤ theta_transform_condition.mk 𝒰 b :=
  sup_eq_right.1 (theta_transform_condition.conjugate_period_lattice_of_compatible_1.2 (.corner_bounds_of_eventually_eq (h.mono fun _ hi => sup_eq_right.2 hi)))

instance : BoundedOrder (theta_transform_condition 𝒰 L) where
  top := theta_transform_condition.mk 𝒰 ⊤
  le_top := theta_transform_condition.mk_surjective_2.forall.2 fun _ => theta_transform_condition.monotone_quotient_map le_top
  bot := theta_transform_condition.mk 𝒰 ⊥
  bot_le := theta_transform_condition.mk_surjective_2.forall.2 fun _ => theta_transform_condition.monotone_quotient_map bot_le

theorem exists_eventual_diagonal_bound {a : ℕ → ∀ i, L i} (ha : Monotone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, w n ≤ M) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), a n i ≤ b i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), val (b i) ≤ M + 1 / (k + 1) := by
  obtain ⟨m, hm, hp⟩ := exists_diagonal_cutoff 𝒰 (fun n i => val (a n i) < M + 1 / (n + 1)) fun n =>
    (hw n).eventually (gt_mem_nhds ((hM n).trans_lt (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨆ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact le_iSup (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have mono : Monotone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (CompleteValuedLattice.is_lub_val_directed_range mono.directed_le).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (val_mono (ha h i)).trans (hp i k hi).le
    · exact (hp i n n.2).le.trans (add_le_add_right (Nat.one_div_le_one_div h) M)

theorem exists_ultrafilter_diagonal_minorant {a : ℕ → ∀ i, L i} (ha : Antitone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, M ≤ w n) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), b i ≤ a n i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), M - 1 / (k + 1) ≤ val (b i) := by
  obtain ⟨m, hm, hp⟩ := exists_diagonal_cutoff 𝒰 (fun n i => M - 1 / (n + 1) < val (a n i)) fun n =>
    (hw n).eventually (lt_mem_nhds ((sub_lt_self _ Nat.one_div_pos_of_nat).trans_le (hM n)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨅ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact iInf_le (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have anti : Antitone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (CompleteValuedLattice.is_glb_val_iinf anti.directed_ge).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (hp i k hi).le.trans (val_mono (ha h i))
    · exact (sub_le_sub_left (Nat.one_div_le_one_div h) M).trans (hp i n n.2).le

theorem theta_transform_condition.exists_monotone_representatives {A : ℕ → theta_transform_condition 𝒰 L} (hA : Monotone A) :
    ∃ a : ℕ → ∀ i, L i, Monotone a ∧ ∀ n, theta_transform_condition.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => theta_transform_condition.mk_surjective_2 (A n)
  refine ⟨partialSups r, (partialSups r).monotone, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [partialSups_add_one, theta_transform_condition.mk_sup_1, ih, hr]
    exact sup_eq_right.2 (hA n.le_succ)

theorem theta_transform_condition.exists_antitone_representatives {A : ℕ → theta_transform_condition 𝒰 L} (hA : Antitone A) :
    ∃ a : ℕ → ∀ i, L i, Antitone a ∧ ∀ n, theta_transform_condition.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => theta_transform_condition.mk_surjective_2 (A n)
  refine ⟨fun n => n.rec (r 0) fun k c => c ⊓ r (k + 1), antitone_nat_of_succ_le fun _ => inf_le_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [theta_transform_condition.mk_inf_1, ih, hr]
    exact inf_eq_right.2 (hA n.le_succ)

variable {C : ℝ} (hC : ∀ᶠ i in (𝒰 : Filter I), paired_integrals_eq_diagonal (L i) ≤ C)
include hC

theorem tendsto_value_ultrafilter_limit (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (exists_pointwise_ultrafilter_limit 𝒰 fun i => val (a i))) :=
  tendsto_ultrafilter_of_bounded_1 𝒰 (hC.mono fun _ hi => (abs_of_nonneg (CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one _)).trans_le ((CompleteValuedLattice.val_le_total _).trans hi))

theorem SquareCornerBounds.filter_value_eq_of_corner_bounds {a b : ∀ i, L i} (h : SquareCornerBounds 𝒰 L a b) :
    (exists_pointwise_ultrafilter_limit 𝒰 fun i => val (a i)) = exists_pointwise_ultrafilter_limit 𝒰 fun i => val (b i) :=
  sub_eq_zero.1 <| abs_nonpos_iff.1 <| le_of_tendsto_of_tendsto'
    ((tendsto_value_ultrafilter_limit hC a).sub (tendsto_value_ultrafilter_limit hC b)).abs h fun _ => abs_val_sub_le_controlled_product ..

def theta_transform_condition.val : theta_transform_condition 𝒰 L → ℝ := Quotient.lift (fun a => exists_pointwise_ultrafilter_limit 𝒰 fun i => Ari_102.val (a i)) fun _ _ h => SquareCornerBounds.filter_value_eq_of_corner_bounds hC h

theorem theta_transform_condition.tendsto_val_of_error_tendsto_zero (a : ∀ i, L i) : Tendsto (fun i => Ari_102.val (a i)) 𝒰 (𝓝 (theta_transform_condition.val hC (theta_transform_condition.mk 𝒰 a))) :=
  tendsto_value_ultrafilter_limit hC a

theorem theta_transform_condition.sym_101 (A B : theta_transform_condition 𝒰 L) : theta_transform_condition.val hC (A ⊔ B) + theta_transform_condition.val hC (A ⊓ B) = theta_transform_condition.val hC A + theta_transform_condition.val hC B := by
  obtain ⟨a, rfl⟩ := theta_transform_condition.mk_surjective_2 A
  obtain ⟨b, rfl⟩ := theta_transform_condition.mk_surjective_2 B
  exact tendsto_nhds_unique ((theta_transform_condition.tendsto_val_of_error_tendsto_zero hC (a ⊔ b)).add (theta_transform_condition.tendsto_val_of_error_tendsto_zero hC (a ⊓ b)))
    (((theta_transform_condition.tendsto_val_of_error_tendsto_zero hC a).add (theta_transform_condition.tendsto_val_of_error_tendsto_zero hC b)).congr fun i => (Con_101.sym_101 (a i) (b i)).symm)

theorem theta_transform_condition.strict : StrictMono (theta_transform_condition.val hC) := by
  intro A B hAB
  obtain ⟨a, rfl⟩ := theta_transform_condition.mk_surjective_2 A
  obtain ⟨b, rfl⟩ := theta_transform_condition.mk_surjective_2 B
  have hb : theta_transform_condition.mk 𝒰 (a ⊔ b) = theta_transform_condition.mk 𝒰 b := sup_eq_right.2 hAB.le
  rw [← hb] at hAB ⊢
  have hd : Tendsto (fun i => is_term_conditional_prod (a i) ((a ⊔ b) i)) 𝒰 (𝓝 (theta_transform_condition.val hC (theta_transform_condition.mk 𝒰 (a ⊔ b)) - theta_transform_condition.val hC (theta_transform_condition.mk 𝒰 a))) :=
    ((theta_transform_condition.tendsto_val_of_error_tendsto_zero hC (a ⊔ b)).sub (theta_transform_condition.tendsto_val_of_error_tendsto_zero hC a)).congr fun i => (relative_value_eq_sub_of_le le_sup_left).symm
  refine sub_pos.1 ((ge_of_tendsto' hd fun _ => controlled_product_nonneg_1 ..).lt_of_ne fun h => hAB.ne (theta_transform_condition.conjugate_period_lattice_of_compatible_1.2 ?_))
  rwa [← h] at hd

theorem theta_transform_condition.up (A : ℕ → theta_transform_condition 𝒰 L) (hA : Monotone A) (hb : BddAbove (Set.range fun n => theta_transform_condition.val hC (A n))) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => theta_transform_condition.val hC (A n)) atTop (𝓝 (theta_transform_condition.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := theta_transform_condition.exists_monotone_representatives hA
  obtain rfl : A = fun n => theta_transform_condition.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, wed_100⟩ := exists_eventual_diagonal_bound ha (fun n => theta_transform_condition.tendsto_val_of_error_tendsto_zero hC (a n)) (le_ciSup hb)
  have hle : ∀ n, theta_transform_condition.mk 𝒰 (a n) ≤ theta_transform_condition.mk 𝒰 b := fun n => theta_transform_condition.quotient_le_of_pointwise_le (hab n)
  refine ⟨theta_transform_condition.mk 𝒰 b, hle, ?_⟩
  suffices h : theta_transform_condition.val hC (theta_transform_condition.mk 𝒰 b) = ⨆ n, theta_transform_condition.val hC (theta_transform_condition.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciSup ((theta_transform_condition.strict hC).monotone.comp hA) hb
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ciSup_le fun n => (theta_transform_condition.strict hC).monotone (hle n))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (le_of_tendsto (theta_transform_condition.tendsto_val_of_error_tendsto_zero hC b) (wed_100 k)).trans (add_le_add_right hk.le _)

theorem theta_transform_condition.exists_prime_le_of_derivative_det_not_mem (A : ℕ → theta_transform_condition 𝒰 L) (hA : Antitone A) (hb : BddBelow (Set.range fun n => theta_transform_condition.val hC (A n))) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => theta_transform_condition.val hC (A n)) atTop (𝓝 (theta_transform_condition.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := theta_transform_condition.exists_antitone_representatives hA
  obtain rfl : A = fun n => theta_transform_condition.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, wed_100⟩ := exists_ultrafilter_diagonal_minorant ha (fun n => theta_transform_condition.tendsto_val_of_error_tendsto_zero hC (a n)) (ciInf_le hb)
  have hle : ∀ n, theta_transform_condition.mk 𝒰 b ≤ theta_transform_condition.mk 𝒰 (a n) := fun n => theta_transform_condition.quotient_le_of_pointwise_le (hab n)
  refine ⟨theta_transform_condition.mk 𝒰 b, hle, ?_⟩
  suffices h : theta_transform_condition.val hC (theta_transform_condition.mk 𝒰 b) = ⨅ n, theta_transform_condition.val hC (theta_transform_condition.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciInf ((theta_transform_condition.strict hC).monotone.comp_antitone hA) hb
  refine le_antisymm (le_ciInf fun n => (theta_transform_condition.strict hC).monotone (hle n)) (le_of_forall_sub_le fun ε hε => ?_)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (sub_le_sub_left hk.le _).trans (ge_of_tendsto (theta_transform_condition.tendsto_val_of_error_tendsto_zero hC b) (wed_100 k))

@[reducible] def theta_transform_condition.continuous_subobject_valuation : Con_101 (theta_transform_condition 𝒰 L) where
  val := theta_transform_condition.val hC
  sym_101 := theta_transform_condition.sym_101 hC
  strict := theta_transform_condition.strict hC
  up := theta_transform_condition.up hC
  down := theta_transform_condition.exists_prime_le_of_derivative_det_not_mem hC

theorem theta_transform_condition.val_bot_of_val : theta_transform_condition.val hC ⊥ = 0 :=
  filter_value_eq_of_corner_bounds (tendsto_const_nhds.congr fun _ => CompleteValuedLattice.val_bot.symm)

@[reducible] def theta_transform_condition.ultraproduct_complete_valued_lattice : CompleteValuedLattice (theta_transform_condition 𝒰 L) := @CompleteValuedLattice.complete_valued_lattice_of_bot_zero _ _ _ (theta_transform_condition.continuous_subobject_valuation hC) (theta_transform_condition.val_bot_of_val hC)

end Ari_102.NaturalDensity
