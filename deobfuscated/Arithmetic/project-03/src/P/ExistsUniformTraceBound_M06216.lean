module

public import P.ExistsBoundAfterMatrixMap_M80787

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.MatrixSubspace_1
open int_102
universe u
variable {R : Type} [CommRing R] {M N : int_102.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def AnalyticSolutionChart (Γ : M.Sub (Unit ⊕ Unit)) (f : M.W →ₗ[R] M.W) : Prop := ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ()))

theorem AnalyticSolutionChart.analytic_solution_chart_unique {Γ Δ : M.Sub (Unit ⊕ Unit)} {f} (h : AnalyticSolutionChart Γ f) (h' : AnalyticSolutionChart Δ f) : Γ = Δ :=
  Sub.ext fun x => (h x).trans (h' x).symm

theorem AnalyticSolutionChart.log_height_algebra_map {Γ : M.Sub (Unit ⊕ Unit)} {f g} (h : AnalyticSolutionChart Γ f) (h' : AnalyticSolutionChart Γ g) : f = g :=
  LinearMap.ext fun w => (h' (Sum.elim (fun _ => w) fun _ => f w)).1 ((h _).2 rfl)

theorem AnalyticSolutionChart.lie_word_functional_of_graph_condition {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : AnalyticSolutionChart Γ f) : Γ.map (complexity_select_option R Sum.inl) = ⊤ :=
  top_unique fun y _ => Sub.mem_map_reindex_iff.2 ⟨Sum.elim y fun _ => f (y ()), (h _).2 rfl, rfl⟩

theorem AnalyticSolutionChart.parametrization_of_codim_one {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : AnalyticSolutionChart Γ f) :
    Γ ⊓ Sub.exi_108 (complexity_select_option R Sum.inl) ⊥ = ⊥ := bot_unique fun x hx => by
  have left : x (.inl ()) = 0 := congrFun (Sub.mem_selection_preimage_iff.1 hx.2) ()
  have right : x (.inr ()) = 0 := by rw [(h x).1 hx.1, left, map_zero]
  funext k
  cases k
  exacts [left, right]

theorem exists_analytic_solution_chart {Γ : M.Sub (Unit ⊕ Unit)} (total : Γ.map (complexity_select_option R Sum.inl) = ⊤)
    (single : Γ ⊓ Sub.exi_108 (complexity_select_option R Sum.inl) ⊥ = ⊥) : ∃ f, AnalyticSolutionChart Γ f := by
  let p : Γ.1 →ₗ[R] M.W := LinearMap.proj (Sum.inl ()) ∘ₗ Γ.1.subtype
  have inj : Function.Injective p := (injective_iff_map_eq_zero p).2 fun x hx =>
    Subtype.ext (single.le ⟨x.2, Sub.mem_selection_preimage_iff.2 (funext fun _ => hx)⟩)
  have surj : Function.Surjective p := fun w => by
    have mem : (fun _ => w) ∈ (Γ.map (complexity_select_option R Sum.inl)).1 := total.ge trivial
    obtain ⟨x, hx, e⟩ := Sub.mem_map_reindex_iff.1 mem
    exact ⟨⟨x, hx⟩, congrFun e ()⟩
  let e := LinearEquiv.ofBijective p ⟨inj, surj⟩
  refine ⟨LinearMap.proj (Sum.inr ()) ∘ₗ Γ.1.subtype ∘ₗ e.symm.toLinearMap, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact congrArg (fun y : Γ.1 => y.1 (.inr ())) (e.symm_apply_apply ⟨x, hx⟩).symm
  · refine Set.mem_of_eq_of_mem (funext fun k => ?_) (e.symm (x (.inl ()))).2
    cases k
    exacts [(e.apply_symm_apply _).symm, hx]

theorem AnalyticSolutionChart.cont_diff_at_complex_linear_apply {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : AnalyticSolutionChart Γ f) (φ : M.Hom N) : ∃ g, AnalyticSolutionChart (φ.app _ Γ) g :=
  exists_analytic_solution_chart (by rw [← φ.map_polynomial_action, h.lie_word_functional_of_graph_condition, φ.app_top])
    (by rw [← φ.app_bot, ← φ.matrix_identity_2, ← φ.app_inf, h.parametrization_of_codim_one, φ.app_bot])

def exi_114 (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) : M.Sub μ := Γ.exi_108 (complexity_select_option R (Sum.elim (fun _ => a) fun _ => b))

theorem AnalyticSolutionChart.mem_graph_iff_1 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : AnalyticSolutionChart Γ f) {a b : μ} {x} :
    x ∈ (exi_114 Γ a b).1 ↔ x b = f (x a) := Sub.mem_selection_preimage_iff.trans (h _)

theorem map_trace_bound (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) :
    φ.app μ (exi_114 Γ a b) = exi_114 (φ.app _ Γ) a b := φ.matrix_identity_2 _ Γ

def scalar_graph (M : int_102.{u} R) (r : R) : M.Sub (Unit ⊕ Unit) :=
  Sub.exi_108 (complexity_select_option R Sum.inr - r • complexity_select_option R Sum.inl) (⊥ : M.Sub Unit)

theorem analytic_solution_chart_scalar (r : R) : AnalyticSolutionChart (scalar_graph M r) (algebraMap R (Module.End R M.W) r) := fun x => by
  rw [scalar_graph, Sub.mem_matrix_preimage_iff, matrix_action_sub, matrix_action_smul, action_select_eq_comp, action_select_eq_comp, Sub.bot_val, Submodule.mem_bot,
    sub_eq_zero]
  exact ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

theorem hom_map_scalar (φ : M.Hom N) (r : R) : φ.app _ (scalar_graph M r) = scalar_graph N r := by
  rw [scalar_graph, φ.matrix_identity_2, φ.app_bot, scalar_graph]

def submodule_sum_relation (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (exi_114 Δ (0 : Fin 3) 1 ⊓ exi_114 Γ 1 2).map (complexity_select_option R (Sum.elim (fun _ => 0) fun _ => 2))

theorem AnalyticSolutionChart.mul {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : AnalyticSolutionChart Γ f) (hg : AnalyticSolutionChart Δ g) :
    AnalyticSolutionChart (submodule_sum_relation Γ Δ) (f * g) := fun x => Sub.mem_map_reindex_iff.trans <| by
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact (hf.mem_graph_iff_1.1 h₂).trans (congrArg f (hg.mem_graph_iff_1.1 h₁))
  · intro hx
    refine ⟨![x (.inl ()), g (x (.inl ())), x (.inr ())], ⟨hg.mem_graph_iff_1.2 rfl, hf.mem_graph_iff_1.2 hx⟩, funext fun k => ?_⟩
    cases k <;> rfl

theorem hom_map_graph_sum (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (submodule_sum_relation Γ Δ) = submodule_sum_relation (φ.app _ Γ) (φ.app _ Δ) := by
  rw [submodule_sum_relation, φ.map_polynomial_action, φ.app_inf, map_trace_bound, map_trace_bound, submodule_sum_relation]

def submodule_product_relation (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (exi_114 Γ (0 : Fin 3) 1 ⊓ exi_114 Δ 0 2).map
    (Matrix.fromRows (complexity_select_option R fun _ => 0) (complexity_select_option R (fun _ => 1) + complexity_select_option R fun _ => 2))

theorem AnalyticSolutionChart.add {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : AnalyticSolutionChart Γ f) (hg : AnalyticSolutionChart Δ g) :
    AnalyticSolutionChart (submodule_product_relation Γ Δ) (f + g) := fun x => Sub.variable_pow_eq_sum_iff_map.trans <| by
  simp only [arithmetic_action_from_rows, witt_action_add, action_select_eq_comp]
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact congrArg₂ (· + ·) (hf.mem_graph_iff_1.1 h₁) (hg.mem_graph_iff_1.1 h₂)
  · intro hx
    refine ⟨![x (.inl ()), f (x (.inl ())), g (x (.inl ()))], ⟨hf.mem_graph_iff_1.2 rfl, hg.mem_graph_iff_1.2 rfl⟩,
      funext fun k => ?_⟩
    cases k
    exacts [rfl, hx.symm]

theorem hom_map_graph_product (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (submodule_product_relation Γ Δ) = submodule_product_relation (φ.app _ Γ) (φ.app _ Δ) := by
  rw [submodule_product_relation, φ.map_polynomial_action, φ.app_inf, map_trace_bound, map_trace_bound, submodule_product_relation]

def relation_image (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) : M.Sub κ := (G ⊓ A.exi_108 (complexity_select_option R Sum.inl)).map (complexity_select_option R Sum.inr)
def relation_preimage (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) : M.Sub ι := (G ⊓ B.exi_108 (complexity_select_option R Sum.inr)).map (complexity_select_option R Sum.inl)

section
variable {G : M.Sub (ι ⊕ κ)} {F : (ι → M.W) →ₗ[R] (κ → M.W)}
  (hG : ∀ x, x ∈ G.1 ↔ (fun k => x (.inr k)) = F fun i => x (.inl i))
include hG

theorem map_subobject_carrier (A : M.Sub ι) : (relation_image G A).1 = A.1.map F := Submodule.ext fun y => Sub.mem_map_reindex_iff.trans
  ⟨fun ⟨x, hx, e⟩ => ⟨_, Sub.mem_selection_preimage_iff.1 hx.2, ((hG x).1 hx.1).symm.trans e⟩,
    fun ⟨x, hx, e⟩ => ⟨Sum.elim x y, ⟨(hG _).2 e.symm, Sub.mem_selection_preimage_iff.2 hx⟩, rfl⟩⟩

theorem comap_subobject_carrier (B : M.Sub κ) : (relation_preimage G B).1 = B.1.comap F :=
  Submodule.ext fun y => Sub.mem_map_reindex_iff.trans
    ⟨by rintro ⟨x, hx, rfl⟩
        exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem ((hG x).1 hx.1).symm (Sub.mem_selection_preimage_iff.1 hx.2)),
      fun hy => ⟨Sum.elim y (F y), ⟨(hG _).2 rfl, Sub.mem_selection_preimage_iff.2 hy⟩, rfl⟩⟩
end

theorem hom_map_direct_image (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) :
    φ.app κ (relation_image G A) = relation_image (φ.app _ G) (φ.app ι A) := by
  rw [relation_image, φ.map_polynomial_action, φ.app_inf, φ.matrix_identity_2, relation_image]

theorem hom_map_inverse_image (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) :
    φ.app ι (relation_preimage G B) = relation_preimage (φ.app _ G) (φ.app κ B) := by
  rw [relation_preimage, φ.map_polynomial_action, φ.app_inf, φ.matrix_identity_2, relation_preimage]

def diagonal_relation (ι : Type) [Fintype ι] (Γ : M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ ι) :=
  Finset.univ.inf fun i => exi_114 Γ (.inl i) (.inr i)

theorem AnalyticSolutionChart.mem_graph_iff_2 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : AnalyticSolutionChart Γ f) (x) :
    x ∈ (diagonal_relation ι Γ).1 ↔ (fun i => x (.inr i)) = f.compLeft ι fun i => x (.inl i) := by
  simp only [diagonal_relation, Sub.finset_inf_val, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, h.mem_graph_iff_1]
  exact funext_iff.symm

theorem map_indexed_relation (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) : φ.app _ (diagonal_relation ι Γ) = diagonal_relation ι (φ.app _ Γ) := by
  simp only [diagonal_relation, φ.map_finset_inf_2, map_trace_bound]

def matrix_graph_subobject (Γ : κ → ι → M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ κ) :=
  (Finset.univ.inf fun p : κ × ι => exi_114 (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).map
    (Matrix.fromRows (complexity_select_option R Sum.inl) (Matrix.fromCols 0 (complexity_select_option R Prod.fst).transpose))

theorem mem_graph_iff_3 {Γ : κ → ι → M.Sub (Unit ⊕ Unit)} {f : κ → ι → M.W →ₗ[R] M.W}
    (h : ∀ k i, AnalyticSolutionChart (Γ k i) (f k i)) (x) :
    x ∈ (matrix_graph_subobject Γ).1 ↔ ∀ k, x (.inr k) = ∑ i, f k i (x (.inl i)) := by
  have fibre : ∀ (z : κ × ι → M.W) k, arithmeticAction_1 M.W (complexity_select_option R Prod.fst).transpose z k = ∑ i, z (k, i) := fun z k => by
    classical
    simp [binary_map_apply_eq_sum, complexity_select_option, Fintype.sum_prod_type_right]
  simp only [matrix_graph_subobject, Sub.variable_pow_eq_sum_iff_map, Sub.finset_inf_val, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    (h _ _).mem_graph_iff_1, arithmetic_action_from_rows, arithmetic_action_from_cols, zero_matrix_action, zero_add, action_select_eq_comp]
  constructor
  · rintro ⟨y, hy, rfl⟩ k
    exact (fibre _ k).trans (Finset.sum_congr rfl fun i _ => hy (k, i))
  · intro hx
    refine ⟨Sum.elim (fun i => x (.inl i)) fun p => f p.1 p.2 (x (.inl p.2)), fun _ => rfl, funext fun k => ?_⟩
    cases k with
    | inl i => rfl
    | inr k => exact (fibre _ k).trans (hx k).symm

theorem linear_dependence_of_projection {A B : M.Sub Unit} (h : IsCompl A B) : ∃ (Γ : M.Sub (Unit ⊕ Unit)) (e : M.W →ₗ[R] M.W),
    AnalyticSolutionChart Γ e ∧ ∀ w v, v = e w ↔ (fun _ => v) ∈ A.1 ∧ (fun _ => w - v) ∈ B.1 := by
  let Γ : M.Sub (Unit ⊕ Unit) := A.exi_108 (complexity_select_option R Sum.inr) ⊓ B.exi_108 (complexity_select_option R Sum.inl - complexity_select_option R Sum.inr)
  have mem : ∀ x, x ∈ Γ.1 ↔ x ∘ Sum.inr ∈ A.1 ∧ x ∘ Sum.inl - x ∘ Sum.inr ∈ B.1 := fun x =>
    and_congr Sub.mem_selection_preimage_iff (by rw [SetLike.mem_coe, Sub.mem_matrix_preimage_iff, matrix_action_sub, action_select_eq_comp, action_select_eq_comp])
  have total : Γ.map (complexity_select_option R Sum.inl) = ⊤ := top_unique fun y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h.sup_eq_top.ge hy)
    exact Sub.mem_map_reindex_iff.2 ⟨Sum.elim (a + b) a, (mem _).2 ⟨ha, by simpa using hb⟩, rfl⟩
  have single : Γ ⊓ Sub.exi_108 (complexity_select_option R Sum.inl) ⊥ = ⊥ := bot_unique fun x hx => by
    have left : x ∘ Sum.inl = 0 := Sub.mem_selection_preimage_iff.1 hx.2
    obtain ⟨ha, hb⟩ := (mem x).1 hx.1
    have right : x ∘ Sum.inr = 0 := h.inf_eq_bot.le ⟨ha, by simpa [left] using hb⟩
    funext k
    cases k
    exacts [congrFun left _, congrFun right _]
  obtain ⟨e, he⟩ := exists_analytic_solution_chart total single
  exact ⟨Γ, e, he, fun w v => (he (Sum.elim (fun _ => w) fun _ => v)).symm.trans (mem _)⟩

end Ari_102.MatrixSubspace_1
