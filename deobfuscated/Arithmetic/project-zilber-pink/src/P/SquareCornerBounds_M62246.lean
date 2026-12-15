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

theorem SquareCornerBounds.hei_100 {a b : ∀ i, L i} {f : I → ℝ} (hf : Tendsto f 𝒰 (𝓝 0))
    (h : ∀ i, is_term_conditional_prod (a i) (b i) ≤ f i) :
    SquareCornerBounds 𝒰 L a b :=
  squeeze_zero (fun _ => controlled_product_nonneg_1 _ _) h hf

theorem SquareCornerBounds.corner_bounds_of_eventually_eq {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) :
    SquareCornerBounds 𝒰 L a b :=
  tendsto_const_nhds.congr' (h.mono fun _ hi => by simp only [hi, controlled_product_self])

theorem SquareCornerBounds.symm {a b : ∀ i, L i} (h : SquareCornerBounds 𝒰 L a b) : SquareCornerBounds 𝒰 L b a :=
  Tendsto.congr (fun _ => controlled_product_with_indicator_comm _ _) h

theorem SquareCornerBounds.trans {a b c : ∀ i, L i} (h : SquareCornerBounds 𝒰 L a b) (h' : SquareCornerBounds 𝒰 L b c) : SquareCornerBounds 𝒰 L a c :=
  SquareCornerBounds.hei_100 (by simpa using Tendsto.add h h') fun i => symm_rel_triangle (a i) (b i) (c i)

theorem SquareCornerBounds.ana_100 {a a' b b' : ∀ i, L i} (h : SquareCornerBounds 𝒰 L a a') (h' : SquareCornerBounds 𝒰 L b b') :
    SquareCornerBounds 𝒰 L (a ⊔ b) (a' ⊔ b') :=
  SquareCornerBounds.hei_100 (by simpa using Tendsto.add h h') fun i =>
    (symm_rel_triangle (a i ⊔ b i) (a' i ⊔ b i) (a' i ⊔ b' i)).trans (add_le_add (join_contraction ..)
      (by rw [sup_comm (a' i), sup_comm (a' i)]; exact join_contraction ..))

theorem SquareCornerBounds.log_quadratic_bound {a a' b b' : ∀ i, L i} (h : SquareCornerBounds 𝒰 L a a') (h' : SquareCornerBounds 𝒰 L b b') :
    SquareCornerBounds 𝒰 L (a ⊓ b) (a' ⊓ b') :=
  SquareCornerBounds.hei_100 (by simpa using Tendsto.add h h') fun i =>
    (symm_rel_triangle (a i ⊓ b i) (a' i ⊓ b i) (a' i ⊓ b' i)).trans (add_le_add (controlled_product_inf_le_1 ..)
      (by rw [inf_comm (a' i), inf_comm (a' i)]; exact controlled_product_inf_le_1 ..))

variable (𝒰 L)

def ultrafilter_setoid : Setoid (∀ i, L i) :=
  ⟨SquareCornerBounds 𝒰 L, fun _ => .corner_bounds_of_eventually_eq (.of_forall fun _ => rfl), .symm, .trans⟩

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

theorem theta_transform_condition.monotone_quotient_map : Monotone (theta_transform_condition.mk 𝒰 (L := L)) := fun _ _ h =>
  sup_eq_right.1 (congrArg (theta_transform_condition.mk 𝒰) (sup_eq_right.2 h))

theorem theta_transform_condition.quotient_le_of_pointwise_le {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i ≤ b i) :
    theta_transform_condition.mk 𝒰 a ≤ theta_transform_condition.mk 𝒰 b :=
  inf_eq_left.1 <| theta_transform_condition.conjugate_period_lattice_of_compatible_1.2 (.corner_bounds_of_eventually_eq (h.mono fun _ => inf_eq_left.2))

instance : BoundedOrder (theta_transform_condition 𝒰 L) where
  top := theta_transform_condition.mk 𝒰 ⊤
  le_top := theta_transform_condition.mk_surjective_2.forall.2 fun _ => theta_transform_condition.monotone_quotient_map le_top
  bot := theta_transform_condition.mk 𝒰 ⊥
  bot_le := theta_transform_condition.mk_surjective_2.forall.2 fun _ => theta_transform_condition.monotone_quotient_map bot_le

theorem exists_eventual_diagonal_bound {a : ℕ → ∀ i, L i} (ha : Monotone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, w n ≤ M) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), a n i ≤ b i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), val (b i) ≤ M + 1 / (k + 1) := by
  obtain ⟨m, hm1, par_101⟩ := exists_diagonal_cutoff 𝒰 (fun n i => val (a n i) ≤ M + 1 / (n + 1))
    fun n => ((hw n).eventually (gt_mem_nhds (lt_add_of_le_of_pos (hM n)
      Nat.one_div_pos_of_nat))).mono fun _ h => h.le
  refine ⟨fun i => ⨆ j : {n : ℕ // (n : ℕ∞) < m i}, a j i, fun n => ?_, fun k => ?_⟩
  · filter_upwards [hm1 (n + 1)] with i hi using
      le_iSup_of_le ⟨n, (Nat.cast_lt.2 n.lt_succ_self).trans_le hi⟩ le_rfl
  refine (hm1 (k + 1)).mono fun i hi => ?_
  have hk : (k : ℕ∞) < m i := (Nat.cast_lt.2 k.lt_succ_self).trans_le hi
  have : Nonempty {n : ℕ // (n : ℕ∞) < m i} := ⟨⟨k, hk⟩⟩
  refine (CompleteValuedLattice.is_lub_val_directed_range ?_).2 ?_
  · exact Monotone.directed_le fun _ _ h => ha h i
  rintro _ ⟨⟨n, hn⟩, rfl⟩
  rcases le_total k n with h | h
  · exact (par_101 i n hn).trans ((add_le_add_iff_left M).2 (Nat.one_div_le_one_div h))
  · exact (val_mono (ha h i)).trans (par_101 i k hk)

theorem exists_ultrafilter_diagonal_minorant {a : ℕ → ∀ i, L i} (ha : Antitone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, M ≤ w n) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), b i ≤ a n i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), M - 1 / (k + 1) ≤ val (b i) := by
  obtain ⟨m, hm1, par_101⟩ := exists_diagonal_cutoff 𝒰 (fun n i => M - 1 / (n + 1) ≤ val (a n i))
    fun n => ((hw n).eventually (lt_mem_nhds ((sub_lt_self M
      Nat.one_div_pos_of_nat).trans_le (hM n)))).mono fun _ h => h.le
  refine ⟨fun i => ⨅ j : {n : ℕ // (n : ℕ∞) < m i}, a j i, fun n => ?_, fun k => ?_⟩
  · filter_upwards [hm1 (n + 1)] with i hi using
      iInf_le_of_le ⟨n, (Nat.cast_lt.2 n.lt_succ_self).trans_le hi⟩ le_rfl
  refine (hm1 (k + 1)).mono fun i hi => ?_
  have hk : (k : ℕ∞) < m i := (Nat.cast_lt.2 k.lt_succ_self).trans_le hi
  have : Nonempty {n : ℕ // (n : ℕ∞) < m i} := ⟨⟨k, hk⟩⟩
  refine (CompleteValuedLattice.is_glb_val_iinf ?_).2 ?_
  · exact Antitone.directed_ge fun _ _ h => ha h i
  rintro _ ⟨⟨n, hn⟩, rfl⟩
  rcases le_total k n with h | h
  · exact (sub_le_sub_left (Nat.one_div_le_one_div h) M).trans (par_101 i n hn)
  · exact (par_101 i k hk).trans (val_mono (ha h i))

theorem theta_transform_condition.exists_monotone_representatives {A : ℕ → theta_transform_condition 𝒰 L} (hA : Monotone A) :
    ∃ a : ℕ → ∀ i, L i, Monotone a ∧ ∀ n, theta_transform_condition.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => theta_transform_condition.mk_surjective_2 (A n)
  refine ⟨fun n => Nat.rec (r 0) (fun k x => x ⊔ r (k + 1)) n,
    monotone_nat_of_le_succ fun n => le_sup_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih => exact (congrArg₂ (· ⊔ ·) ih (hr _)).trans (sup_eq_right.2 (hA n.le_succ))

theorem theta_transform_condition.exists_antitone_representatives {A : ℕ → theta_transform_condition 𝒰 L} (hA : Antitone A) :
    ∃ a : ℕ → ∀ i, L i, Antitone a ∧ ∀ n, theta_transform_condition.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => theta_transform_condition.mk_surjective_2 (A n)
  refine ⟨fun n => Nat.rec (r 0) (fun k x => x ⊓ r (k + 1)) n,
    antitone_nat_of_succ_le fun n => inf_le_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih => exact (congrArg₂ (· ⊓ ·) ih (hr _)).trans (inf_eq_right.2 (hA n.le_succ))

variable {C : ℝ} (hC : ∀ᶠ i in (𝒰 : Filter I), paired_integrals_eq_diagonal (L i) ≤ C)
include hC

theorem tendsto_value_ultrafilter_limit (a : ∀ i, L i) :
    Tendsto (fun i => val (a i)) 𝒰 (𝓝 (exists_pointwise_ultrafilter_limit 𝒰 fun i => val (a i))) :=
  tendsto_ultrafilter_of_bounded_1 𝒰 (hC.mono fun _ hi =>
    (abs_of_nonneg (CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one _)).trans_le ((CompleteValuedLattice.val_le_total _).trans hi))

theorem SquareCornerBounds.filter_value_eq_of_corner_bounds {a b : ∀ i, L i} (h : SquareCornerBounds 𝒰 L a b) :
    (exists_pointwise_ultrafilter_limit 𝒰 fun i => val (a i)) = exists_pointwise_ultrafilter_limit 𝒰 fun i => val (b i) := by
  refine (Ari_102.filter_value_eq_of_corner_bounds ?_).symm
  simpa using (tendsto_value_ultrafilter_limit hC a).sub (squeeze_zero_norm (fun i => abs_val_sub_le_controlled_product _ _) h)

def theta_transform_condition.val : theta_transform_condition 𝒰 L → ℝ :=
  Quotient.lift (fun a => exists_pointwise_ultrafilter_limit 𝒰 fun i => Ari_102.val (a i)) fun _ _ h => SquareCornerBounds.filter_value_eq_of_corner_bounds hC h

theorem theta_transform_condition.tendsto_val_of_error_tendsto_zero (a : ∀ i, L i) :
    Tendsto (fun i => Ari_102.val (a i)) 𝒰 (𝓝 (theta_transform_condition.val hC (theta_transform_condition.mk 𝒰 a))) :=
  tendsto_value_ultrafilter_limit hC a

theorem theta_transform_condition.sym_101 (A B : theta_transform_condition 𝒰 L) :
    theta_transform_condition.val hC (A ⊔ B) + theta_transform_condition.val hC (A ⊓ B) = theta_transform_condition.val hC A + theta_transform_condition.val hC B := by
  induction A, B using Quotient.inductionOn₂ with | _ a b
  exact tendsto_nhds_unique (((theta_transform_condition.tendsto_val_of_error_tendsto_zero hC (a ⊔ b)).add (theta_transform_condition.tendsto_val_of_error_tendsto_zero hC (a ⊓ b))).congr
    fun i => Con_101.sym_101 (a i) (b i)) ((theta_transform_condition.tendsto_val_of_error_tendsto_zero hC a).add (theta_transform_condition.tendsto_val_of_error_tendsto_zero hC b))

theorem theta_transform_condition.strict : StrictMono (theta_transform_condition.val hC) := by
  intro A B hAB
  obtain ⟨a, rfl⟩ := theta_transform_condition.mk_surjective_2 A
  obtain ⟨b, rfl⟩ := theta_transform_condition.mk_surjective_2 B
  have e := (inf_eq_left.2 hAB.le).symm
  rw [e] at hAB ⊢
  have hd := ((theta_transform_condition.tendsto_val_of_error_tendsto_zero hC b).sub (theta_transform_condition.tendsto_val_of_error_tendsto_zero hC (a ⊓ b))).congr fun i =>
    (relative_value_eq_sub_of_le (inf_le_right : a i ⊓ b i ≤ b i)).symm
  exact (sub_nonneg.1 (ge_of_tendsto' hd fun i => controlled_product_nonneg_1 _ _)).lt_of_ne fun h =>
    hAB.ne (theta_transform_condition.conjugate_period_lattice_of_compatible_1.2 (by rwa [h, sub_self] at hd))

theorem theta_transform_condition.up (A : ℕ → theta_transform_condition 𝒰 L) (hA : Monotone A)
    (hb : BddAbove (Set.range fun n => theta_transform_condition.val hC (A n))) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => theta_transform_condition.val hC (A n)) atTop (𝓝 (theta_transform_condition.val hC B)) := by
  obtain ⟨a, ha, h_le_6884⟩ := theta_transform_condition.exists_monotone_representatives hA
  obtain ⟨b, hab, h_le_6898⟩ := exists_eventual_diagonal_bound (w := fun n => theta_transform_condition.val hC (A n)) ha
    (fun n => by simpa only [h_le_6884 n] using theta_transform_condition.tendsto_val_of_error_tendsto_zero hC (a n)) (le_ciSup hb)
  have hle : ∀ n, A n ≤ theta_transform_condition.mk 𝒰 b := fun n => h_le_6884 n ▸ theta_transform_condition.quotient_le_of_pointwise_le (hab n)
  refine ⟨theta_transform_condition.mk 𝒰 b, hle, ?_⟩
  rw [le_antisymm (sub_nonpos.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k =>
      sub_le_iff_le_add'.2 (le_of_tendsto (theta_transform_condition.tendsto_val_of_error_tendsto_zero hC b) (h_le_6898 k))))
      (ciSup_le fun n => (theta_transform_condition.strict hC).monotone (hle n))]
  exact tendsto_atTop_ciSup ((theta_transform_condition.strict hC).monotone.comp hA) hb

theorem theta_transform_condition.exists_prime_le_of_derivative_det_not_mem (A : ℕ → theta_transform_condition 𝒰 L) (hA : Antitone A)
    (hb : BddBelow (Set.range fun n => theta_transform_condition.val hC (A n))) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => theta_transform_condition.val hC (A n)) atTop (𝓝 (theta_transform_condition.val hC B)) := by
  obtain ⟨a, ha, h_le_6884⟩ := theta_transform_condition.exists_antitone_representatives hA
  obtain ⟨b, hab, h_le_6898⟩ := exists_ultrafilter_diagonal_minorant (w := fun n => theta_transform_condition.val hC (A n)) ha
    (fun n => by simpa only [h_le_6884 n] using theta_transform_condition.tendsto_val_of_error_tendsto_zero hC (a n)) (ciInf_le hb)
  have hle : ∀ n, theta_transform_condition.mk 𝒰 b ≤ A n := fun n => h_le_6884 n ▸ theta_transform_condition.quotient_le_of_pointwise_le (hab n)
  refine ⟨theta_transform_condition.mk 𝒰 b, hle, ?_⟩
  rw [le_antisymm (le_ciInf fun n => (theta_transform_condition.strict hC).monotone (hle n))
      (sub_nonpos.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k =>
        sub_le_comm.1 (ge_of_tendsto (theta_transform_condition.tendsto_val_of_error_tendsto_zero hC b) (h_le_6898 k))))]
  exact tendsto_atTop_ciInf ((theta_transform_condition.strict hC).monotone.comp_antitone hA) hb

@[reducible] def theta_transform_condition.continuous_subobject_valuation : Con_101 (theta_transform_condition 𝒰 L) where
  val := theta_transform_condition.val hC
  sym_101 := theta_transform_condition.sym_101 hC
  strict := theta_transform_condition.strict hC
  up := theta_transform_condition.up hC
  down := theta_transform_condition.exists_prime_le_of_derivative_det_not_mem hC

theorem theta_transform_condition.val_bot_of_val : theta_transform_condition.val hC ⊥ = 0 :=
  tendsto_nhds_unique (theta_transform_condition.tendsto_val_of_error_tendsto_zero hC ⊥)
    (tendsto_const_nhds.congr fun i => (CompleteValuedLattice.val_bot (L := L i)).symm)

@[reducible] def theta_transform_condition.ultraproduct_complete_valued_lattice : CompleteValuedLattice (theta_transform_condition 𝒰 L) := @CompleteValuedLattice.complete_valued_lattice_of_bot_zero _ _ _ (theta_transform_condition.continuous_subobject_valuation hC) (theta_transform_condition.val_bot_of_val hC)

end Ari_102.NaturalDensity
