import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 0
open Finset Function
abbrev GameString (n : ℕ) := Fin n → Fin 3
abbrev initialState (n : ℕ) : GameString n := fun _ => 0
abbrev isValidMove {n : ℕ} (s1 s2 : GameString n) : Prop :=
  (∃! i : Fin n, s1 i ≠ s2 i) ∧
  ∀ i : Fin n, s1 i ≠ s2 i →
    ((s1 i).val + 1 = (s2 i).val ∨ (s2 i).val + 1 = (s1 i).val)
abbrev IsValidGamePlay {n : ℕ} (play : List (GameString n)) : Prop :=
  play.Chain isValidMove (initialState n) ∧
  (initialState n :: play).Nodup
inductive HasWinningStrategy (n : ℕ) : List (GameString n) → Prop where
  | win (play : List (GameString n)) (s : GameString n) :
      IsValidGamePlay (play ++ [s]) →
      (∀ s', IsValidGamePlay (play ++ [s, s']) → HasWinningStrategy n (play ++ [s, s'])) →
      HasWinningStrategy n play
abbrev AliceHasWinningStrategy (n : ℕ) : Prop := HasWinningStrategy n []



lemma putnam_2025_a3_3_0 (n : ℕ) (strategy : GameString n → GameString n) (s : GameString n) (k : Fin n)
  (h : strategy s = initialState n) :
  strategy s k = (0 : Fin 3) :=
by
  calc
    strategy s k = initialState n k := by rw [h]
    _            = (0 : Fin 3)      := rfl

lemma putnam_2025_a3_3 (n : ℕ) (hn : 1 ≤ n)
  (flip : Fin 3 → Fin 3)
  (h_flip_def : flip = fun (x : Fin 3) =>
    if x = (1 : Fin 3) then (2 : Fin 3)
    else if x = (2 : Fin 3) then (1 : Fin 3) else (0 : Fin 3))
  (flip_inv : ∀ (x : Fin 3), flip (flip x) = x)
  (flip_ne_self : ∀ (x : Fin 3), x ≠ (0 : Fin 3) → flip x ≠ x)
  (flip_ne_zero : ∀ (x : Fin 3), x ≠ (0 : Fin 3) → flip x ≠ (0 : Fin 3))
  (flip_valid : ∀ (x : Fin 3), x ≠ (0 : Fin 3) → (x : ℕ) + 1 = (flip x : ℕ) ∨ (flip x : ℕ) + 1 = (x : ℕ))
  (strategy : GameString n → GameString n)
  (h_strategy_def : strategy = fun (s : GameString n) =>
    let nz : Finset (Fin n) := Finset.univ.filter (fun i => s i ≠ (0 : Fin 3));
    if h : nz.Nonempty then
      let k := nz.max' h;
      update s k (flip (s k))
    else s)
  (strat_basic : ∀ (s : GameString n),
    s ≠ initialState n →
      ∃ (k : Fin n),
        s k ≠ (0 : Fin 3) ∧
          strategy s = update s k (flip (s k)) ∧ ∀ (j : Fin n), s j ≠ (0 : Fin 3) → j ≤ k)
  (s : GameString n)
  (hs : s ≠ initialState n) :
  strategy (strategy s) = s :=
by
  obtain ⟨k, h_s_k_nz, h_strat_s, h_k_max⟩ := strat_basic s hs
  have h_s'_k_val : strategy s k = flip (s k) := by
    rw [h_strat_s]
    rw [Function.update_apply]
    simp only [if_true]
  have h_s'_k_nz : strategy s k ≠ 0 := by
    rw [h_s'_k_val]
    exact flip_ne_zero (s k) h_s_k_nz
  have h_s'_ne_init : strategy s ≠ initialState n := by
    intro h
    have h_contra : strategy s k = 0 := by exact congrFun h k
    rw [h_contra] at h_s'_k_nz
    contradiction
  obtain ⟨k', h_s'_k'_nz, h_strat_s', h_k'_max⟩ := strat_basic (strategy s) h_s'_ne_init
  have h_k_le_k' : k ≤ k' := h_k'_max k h_s'_k_nz
  have h_k'_le_k : k' ≤ k := by
    by_cases h_eq : k' = k
    .
      rw [h_eq]
    .
      have h_s_val_k' : strategy s k' = s k' := by
        rw [h_strat_s, Function.update_apply]
        simp [h_eq]
      rw [h_s_val_k'] at h_s'_k'_nz
      exact h_k_max k' h_s'_k'_nz
  have h_k_eq_k' : k = k' := le_antisymm h_k_le_k' h_k'_le_k
  subst h_k_eq_k'
  funext i
  rw [h_strat_s', h_strat_s]
  by_cases hi : i = k
  .
    subst hi
    rw [Function.update_apply]
    simp only [if_true]
    rw [Function.update_apply]
    simp only [if_true]
    rw [flip_inv]
  .
    rw [Function.update_apply]
    simp only [hi, if_false]
    rw [Function.update_apply]
    simp only [hi, if_false]

lemma putnam_2025_a3_1 (n : ℕ) (s : GameString n) (nz : Finset (Fin n))
  (h_nz : nz = filter (fun i => s i ≠ (0 : Fin 3)) univ)
  (h : nz.Nonempty) (k : Fin n) (h_k : k = nz.max' h) :
  s k ≠ (0 : Fin 3) := by
  have hk_mem : k ∈ nz := by
    rw [h_k]
    apply max'_mem
  rw [h_nz] at hk_mem
  rw [mem_filter] at hk_mem
  exact hk_mem.2

lemma putnam_2025_a3_0 (n : ℕ) (hn : 1 ≤ n) (s : GameString n) (hs : s ≠ initialState n)
    (nz : Finset (Fin n))
    (h_nz : nz = ({i : Fin n | s i ≠ (0 : Fin 3)} : Finset (Fin n))) :
    nz.Nonempty := by
  by_contra h_not_nonempty
  rw [Finset.nonempty_iff_ne_empty, not_not] at h_not_nonempty
  rw [h_nz] at h_not_nonempty
  have h_forall_zero : ∀ i : Fin n, s i = 0 := by
    intro i
    by_contra h_ne_zero
    have h_in_structure : i ∈ ({j : Fin n | s j ≠ 0} : Finset (Fin n)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h_ne_zero
    rw [h_not_nonempty] at h_in_structure
    exact Finset.not_mem_empty i h_in_structure
  have h_eq_init : s = initialState n := by
    funext i
    exact h_forall_zero i
  exact hs h_eq_init

lemma putnam_2025_a3_6_5 (n : ℕ) (hn : 1 ≤ n)
  (strategy : GameString n → GameString n)
  (Balanced : List (GameString n) → Prop)
  (h_Balanced_def : Balanced = fun (play : List (GameString n)) => ∀ s ∈ play, s ≠ initialState n → strategy s ∈ play)
  (play : List (GameString n))
  (s : GameString n)
  (IH : ∀ (s' : GameString n) (a : IsValidGamePlay (play ++ [s, s'])),
    (∀ s_1 ∈ play ++ [s, s'], s_1 ≠ initialState n → strategy s_1 ∈ play ++ [s, s']) → False)
  (s' : GameString n)
  (h_s'_def : s' = strategy s)
  (h_valid_next : IsValidGamePlay (play ++ [s, s']))
  (h_bal_next : Balanced (play ++ [s, s'])) :
  False := by
  rw [h_Balanced_def] at h_bal_next
  specialize IH s'
  specialize IH h_valid_next
  exact IH h_bal_next

lemma putnam_2025_a3_6_1 (n : ℕ) (hn : 1 ≤ n) (s s' : GameString n) (h_move : isValidMove s s') :
  s ≠ s' :=
by
  have h_unique : ∃! i : Fin n, s i ≠ s' i := h_move.1
  have h_exists : ∃ i : Fin n, s i ≠ s' i := h_unique.exists
  obtain ⟨k, hk⟩ := h_exists
  have h_diff_imp_ne : (∃ i, s i ≠ s' i) → s ≠ s' := by
    intro h_witness
    intro h_eq
    obtain ⟨i, hi⟩ := h_witness
    rw [h_eq] at hi
    contradiction
  apply h_diff_imp_ne
  exact ⟨k, hk⟩

lemma putnam_2025_a3_6_2 (n : ℕ) (hn : 1 ≤ n) (play : List (GameString n)) (s s' : GameString n)
  (h_s'_ne_init : s' ≠ initialState n)
  (h_s'_notin_play : s' ∉ play)
  (h_s_ne_s' : s ≠ s') :
  s' ∉ initialState n :: (play ++ [s]) :=
by
  rw [List.mem_cons, not_or]
  constructor
  .
    exact h_s'_ne_init
  .
    rw [List.mem_append, not_or]
    constructor
    .
      exact h_s'_notin_play
    .
      rw [List.mem_singleton]
      exact h_s_ne_s'.symm

lemma putnam_2025_a3_6_4 (n : ℕ) (hn : 1 ≤ n)
  (strategy : GameString n → GameString n)
  (Balanced : List (GameString n) → Prop)
  (h_Balanced_def : Balanced = fun (play : List (GameString n)) => ∀ s ∈ play, s ≠ initialState n → strategy s ∈ play)
  (play : List (GameString n))
  (s : GameString n)
  (h_bal : ∀ s_1 ∈ play, s_1 ≠ initialState n → strategy s_1 ∈ play)
  (h_s_ne_init : s ≠ initialState n)
  (s' : GameString n)
  (h_s'_def : s' = strategy s)
  (h_s'_ne_init : s' ≠ initialState n)
  (h_inv : strategy s' = s) :
  Balanced (play ++ [s, s']) :=
by
  rw [h_Balanced_def]
  intro x h_mem h_neq
  simp [List.mem_append, List.mem_cons] at h_mem ⊢
  rcases h_mem with h_in_play | rfl | rfl
  .
    left
    exact h_bal x h_in_play h_neq
  ·
    right; right
    rw [← h_s'_def]
  ·
    right; left
    rw [h_inv]

lemma putnam_2025_a3_6_0 (n : ℕ)
  (strategy : GameString n → GameString n)
  (play : List (GameString n))
  (s : GameString n)
  (h_bal : ∀ x ∈ play, x ≠ initialState n → strategy x ∈ play)
  (h_nodup : (initialState n :: (play ++ [s])).Nodup)
  (s' : GameString n)
  (h_s'_def : s' = strategy s)
  (h_s'_ne_init : s' ≠ initialState n)
  (h_inv : strategy s' = s) :
  s' ∉ play := by
  intro h_s'_in_play
  have h_strategy_s'_in_play : strategy s' ∈ play :=
    h_bal s' h_s'_in_play h_s'_ne_init
  rw [h_inv] at h_strategy_s'_in_play
  have h_tail_nodup : (play ++ [s]).Nodup := List.Nodup.of_cons h_nodup
  have h_disjoint := List.disjoint_of_nodup_append h_tail_nodup
  exact h_disjoint h_strategy_s'_in_play (List.mem_singleton_self s)

lemma putnam_2025_a3_6_3_1_1_0_0_0_0_0_0_0_0_1 (n : ℕ) (s s' t : GameString n) (ts : List (GameString n)) (head s_init : GameString n)
    (h_move : isValidMove (n := n) s s')
    (ih : ∀ (head s_init : GameString n),
      List.Chain (isValidMove (n := n)) s_init (head :: (ts ++ [s])) →
      List.Chain (isValidMove (n := n)) s_init (head :: (ts ++ [s] ++ [s'])))
    (h_chain : List.Chain (isValidMove (n := n)) s_init (head :: t :: (ts ++ [s]))) :
    List.Chain (isValidMove (n := n)) s_init (head :: t :: (ts ++ [s] ++ [s'])) := by
  cases h_chain
  next val_init_head chain_tail =>
    exact List.Chain.cons val_init_head (ih t head chain_tail)

lemma putnam_2025_a3_6_3_1_1_0_0_0_0_0_0_0_0_0 (n : ℕ) (s s' head s_init : GameString n)
  (h_move : isValidMove s s')
  (h_chain : List.Chain (isValidMove (n := n)) s_init [head, s]) :
  List.Chain (isValidMove (n := n)) s_init [head, s, s'] :=
by
  have ⟨h1, t1⟩ := List.chain_cons.mp h_chain
  have ⟨h2, _⟩  := List.chain_cons.mp t1
  apply List.Chain.cons h1
  apply List.Chain.cons h2
  apply List.Chain.cons h_move
  exact List.Chain.nil

lemma putnam_2025_a3_6_3_1_1_0_0_0_0_0_0_0_0 (n : ℕ) (s s' head s_init : GameString n) (tail : List (GameString n))
  (h_move : isValidMove s s')
  (h_chain : List.Chain (isValidMove (n := n)) s_init (head :: (tail ++ [s]))) :
  List.Chain (isValidMove (n := n)) s_init (head :: tail ++ [s] ++ [s']) :=
by
  induction tail generalizing head s_init with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.append_assoc, List.singleton_append] at *
    exact putnam_2025_a3_6_3_1_1_0_0_0_0_0_0_0_0_0 n s s' head s_init h_move h_chain
  | cons t ts ih =>
    simp only [List.cons_append, List.chain_cons] at *
    exact putnam_2025_a3_6_3_1_1_0_0_0_0_0_0_0_0_1 n s s' t ts head s_init h_move ih h_chain

lemma putnam_2025_a3_6_3_1_1_0_0_0_0_0_0_0 (n : ℕ) (s s' head s_init : GameString n) (tail : List (GameString n))
    (h_move : isValidMove (n := n) s s')
    (h_chain : List.Chain (isValidMove (n := n)) s_init (head :: (tail ++ [s]))) :
  List.Chain (isValidMove (n := n)) s_init (head :: (tail ++ [s]) ++ [s']) := by
  rw [← List.cons_append]
  exact putnam_2025_a3_6_3_1_1_0_0_0_0_0_0_0_0 n s s' head s_init tail h_move h_chain

lemma putnam_2025_a3_6_3_1_1_0_0_0_0_0_0 (n : ℕ) (s s' head s_init : GameString n) (tail : List (GameString n))
  (h_move : isValidMove (n := n) s s')
  (h_chain : List.Chain (isValidMove (n := n)) s_init (head :: (tail ++ [s]))) :
  List.Chain (isValidMove (n := n)) s_init (head :: (tail ++ [s] ++ [s'])) := by
  rw [← List.cons_append]
  exact putnam_2025_a3_6_3_1_1_0_0_0_0_0_0_0 n s s' head s_init tail h_move h_chain

lemma putnam_2025_a3_6_3_1_1_0_0_0_0_0 (n : ℕ) (s s' head s_init : GameString n) (tail : List (GameString n))
  (h_move : isValidMove s s')
  (h_chain : List.Chain (isValidMove (n := n)) s_init (head :: (tail ++ [s]))) :
  List.Chain (isValidMove (n := n)) s_init (head :: (tail ++ [s] ++ [s'])) := by
  exact putnam_2025_a3_6_3_1_1_0_0_0_0_0_0 n s s' head s_init tail h_move h_chain

lemma putnam_2025_a3_6_3_1_1_0_0_0_0 (n : ℕ) (s s' head s_init : GameString n) (tail : List (GameString n))
  (h_move : isValidMove s s')
  (h_chain : List.Chain (isValidMove (n := n)) s_init (head :: (tail ++ [s]))) :
  List.Chain (isValidMove (n := n)) s_init (head :: (tail ++ [s]) ++ [s']) :=
by
  rw [List.cons_append]
  exact putnam_2025_a3_6_3_1_1_0_0_0_0_0 n s s' head s_init tail h_move h_chain

lemma putnam_2025_a3_6_3_1_1_0_0_0 (n : ℕ) (s s' : GameString n) (head : GameString n) (tail : List (GameString n))
  (s_init : GameString n)
  (h_move : isValidMove (n := n) s s')
  (h_chain : List.Chain (isValidMove (n := n)) s_init (head :: (tail ++ [s]))) :
  List.Chain (isValidMove (n := n)) s_init (head :: (tail ++ [s]) ++ [s']) :=
by
  exact putnam_2025_a3_6_3_1_1_0_0_0_0 n s s' head s_init tail h_move h_chain

lemma putnam_2025_a3_6_3_1_1_0_0 (n : ℕ) (s s' : GameString n) (h_move : isValidMove (n := n) s s')
  (head : GameString n) (tail : List (GameString n)) (s_init : GameString n)
  (h_chain : List.Chain (isValidMove (n := n)) s_init (head :: (tail ++ [s]))) :
  List.Chain (isValidMove (n := n)) s_init (head :: (tail ++ s :: ([] ++ [s']))) :=
by
  have list_struct_eq : head :: (tail ++ s :: ([] ++ [s'])) = (head :: (tail ++ [s])) ++ [s'] := by
    simp only [List.nil_append, List.cons_append, List.append_assoc, List.singleton_append]
  rw [list_struct_eq]
  exact putnam_2025_a3_6_3_1_1_0_0_0_0 n s s' head s_init tail h_move h_chain

lemma putnam_2025_a3_6_3_1_1_0 (n : ℕ) (s s' : GameString n) (h_move : isValidMove (n := n) s s')
  (head : GameString n) (tail : List (GameString n))
  (s_init : GameString n) (h_start : initialState n = s_init)
  (h_chain : List.Chain (isValidMove (n := n)) s_init (head :: (tail ++ [s]))) :
  List.Chain (isValidMove (n := n)) s_init (head :: (tail ++ ([s] ++ [s']))) := by
  simp only [List.append_assoc, List.cons_append] at *
  exact putnam_2025_a3_6_3_1_1_0_0 n s s' h_move head tail s_init h_chain

lemma putnam_2025_a3_6_3_1_1 (n : ℕ) (s s' : GameString n) (h_move : isValidMove (n := n) s s')
  (head : GameString n) (tail : List (GameString n))
  (s_init : GameString n) (h_start : initialState n = s_init)
  (h_chain : List.Chain (isValidMove (n := n)) s_init (head :: (tail ++ [s]))) :
  List.Chain (isValidMove (n := n)) s_init (head :: (tail ++ [s, s'])) := by
  rw [show [s, s'] = [s] ++ [s'] by rfl]
  exact putnam_2025_a3_6_3_1_1_0 n s s' h_move head tail s_init h_start h_chain

lemma putnam_2025_a3_6_3_1_0 (n : ℕ) (s s' : GameString n) (h_move : isValidMove (n := n) s s')
  (s_init : GameString n) (h_start : initialState n = s_init)
  (h_chain : List.Chain (isValidMove (n := n)) s_init [s]) :
  List.Chain (isValidMove (n := n)) s_init [s, s'] :=
by
  have h_init_s : isValidMove s_init s := by
    cases h_chain
    assumption
  apply List.Chain.cons
  exact h_init_s
  apply List.Chain.cons
  exact h_move
  exact List.Chain.nil

lemma putnam_2025_a3_6_3_1 (n : ℕ)
  (play : List (GameString n))
  (s s' : GameString n)
  (h_chain : List.Chain (isValidMove (n := n)) (initialState n) (play ++ [s]))
  (h_move : isValidMove (n := n) s s') :
  List.Chain (isValidMove (n := n)) (initialState n) (play ++ [s] ++ [s']) :=
by
  rw [List.append_assoc, List.singleton_append]
  generalize h_start : initialState n = s_init at h_chain ⊢
  induction play generalizing s_init with
  | nil =>
    simp only [List.nil_append] at h_chain ⊢
    exact putnam_2025_a3_6_3_1_0 n s s' h_move s_init h_start h_chain
  | cons head tail ih =>
    simp only [List.cons_append] at h_chain ⊢
    exact putnam_2025_a3_6_3_1_1 n s s' h_move head tail s_init h_start h_chain

lemma putnam_2025_a3_6_3_2_0 (n : ℕ) (hn : 1 ≤ n) (play : List (GameString n)) (s s' : GameString n)
  (h_s'_fresh : s' ∉ initialState n :: (play ++ [s]))
  (L : List (GameString n)) (hL : L = initialState n :: (play ++ [s])) :
  ∀ a ∈ L, ∀ b ∈ [s'], a ≠ b := by
  intros a ha b hb
  rw [List.mem_singleton] at hb
  rw [← hL] at h_s'_fresh
  rw [hb]
  intro h_eq
  rw [h_eq] at ha
  exact h_s'_fresh ha

lemma putnam_2025_a3_6_3_2 (n : ℕ) (hn : 1 ≤ n) (play : List (GameString n)) (s s' : GameString n)
    (h_chain : List.Chain (isValidMove) (initialState n) (play ++ [s]))
    (h_nodup : (initialState n :: (play ++ [s])).Nodup)
    (h_move : isValidMove s s')
    (h_s'_fresh : s' ∉ initialState n :: (play ++ [s])) :
    (initialState n :: (play ++ [s] ++ [s'])).Nodup := by
  let L := initialState n :: (play ++ [s])
  have h_eq : initialState n :: (play ++ [s] ++ [s']) = L ++ [s'] := by
    simp [L, List.append_assoc, List.cons_append]
  rw [h_eq, List.nodup_append]
  refine ⟨h_nodup, List.nodup_singleton s', ?_⟩
  exact fun (a : GameString n) (a_1 : a ∈ L) (b : GameString n) (a_2 : b ∈ [s']) ↦
    putnam_2025_a3_6_3_2_0 n hn play s s' h_s'_fresh (initialState n :: (play ++ [s])) rfl a a_1 b
      a_2

lemma putnam_2025_a3_6_3_0 {n : ℕ} (play : List (GameString n)) (s s' : GameString n) :
  play ++ [s, s'] = play ++ [s] ++ [s'] :=
by
  simp

lemma putnam_2025_a3_6_3 (n : ℕ) (hn : 1 ≤ n)
  (play : List (GameString n))
  (s s' : GameString n)
  (h_chain : List.Chain isValidMove (initialState n) (play ++ [s]))
  (h_nodup : (initialState n :: (play ++ [s])).Nodup)
  (h_move : isValidMove s s')
  (h_s'_fresh : s' ∉ initialState n :: (play ++ [s])) :
  IsValidGamePlay (play ++ [s, s']) := by
  dsimp [IsValidGamePlay]
  have h_assoc : play ++ [s, s'] = (play ++ [s]) ++ [s'] := by exact putnam_2025_a3_6_3_0 play s s'
  constructor
  .
    rw [h_assoc]
    exact putnam_2025_a3_6_3_1 n play s s' h_chain h_move
  .
    rw [h_assoc]
    exact putnam_2025_a3_6_3_2 n hn play s s' h_chain h_nodup h_move h_s'_fresh

lemma putnam_2025_a3_6 (n : ℕ) (hn : 1 ≤ n)
  (flip : Fin 3 → Fin 3)
  (h_flip_def : flip = fun (x : Fin 3) =>
    if x = (1 : Fin 3) then (2 : Fin 3)
    else if x = (2 : Fin 3) then (1 : Fin 3) else (0 : Fin 3))
  (flip_inv : ∀ (x : Fin 3), flip (flip x) = x)
  (flip_ne_self : ∀ (x : Fin 3), x ≠ (0 : Fin 3) → flip x ≠ x)
  (flip_ne_zero : ∀ (x : Fin 3), x ≠ (0 : Fin 3) → flip x ≠ (0 : Fin 3))
  (flip_valid : ∀ (x : Fin 3), x ≠ (0 : Fin 3) → (x : ℕ) + 1 = (flip x : ℕ) ∨ (flip x : ℕ) + 1 = (x : ℕ))
  (strategy : GameString n → GameString n)
  (h_strategy_def : strategy = fun (s : GameString n) =>
    let nz : Finset (Fin n) := {i : Fin n | s i ≠ (0 : Fin 3)};
    if h : nz.Nonempty then
      let k := nz.max' h;
      update s k (flip (s k))
    else s)
  (strat_basic : ∀ (s : GameString n), s ≠ initialState n →
      ∃ (k : Fin n), s k ≠ (0 : Fin 3) ∧
        strategy s = update s k (flip (s k)) ∧ ∀ (j : Fin n), s j ≠ (0 : Fin 3) → j ≤ k)
  (strat_inv : ∀ (s : GameString n), s ≠ initialState n → strategy (strategy s) = s)
  (strat_valid : ∀ (s : GameString n), s ≠ initialState n → isValidMove s (strategy s))
  (strat_ne_initial : ∀ (s : GameString n), s ≠ initialState n → strategy s ≠ initialState n)
  (Balanced : List (GameString n) → Prop)
  (h_Balanced_def : Balanced = fun (play : List (GameString n)) => ∀ s ∈ play, s ≠ initialState n → strategy s ∈ play) :
  ∀ (play : List (GameString n)) (a : HasWinningStrategy n play), Balanced play → False :=
by
  intro play a h_bal
  rw [h_Balanced_def] at h_bal
  induction a with
  | win play s h_valid h_bob IH =>
    rcases h_valid with ⟨h_chain, h_nodup⟩
    have h_s_ne_init : s ≠ initialState n := by
      intro h
      rw [List.nodup_cons] at h_nodup
      apply h_nodup.1
      rw [← h, List.mem_append]
      right; apply List.mem_singleton_self
    let s' := strategy s
    have h_s'_ne_init : s' ≠ initialState n := strat_ne_initial s h_s_ne_init
    have h_inv : strategy s' = s := strat_inv s h_s_ne_init
    have h_move : isValidMove s s' := strat_valid s h_s_ne_init
    have h_s'_notin_play : s' ∉ play := by
      exact
      putnam_2025_a3_6_0 n strategy play s h_bal h_nodup s' rfl (strat_ne_initial s h_s_ne_init)
        (strat_inv s h_s_ne_init)
    have h_s_ne_s' : s ≠ s' := by exact putnam_2025_a3_6_1 n hn s s' (strat_valid s h_s_ne_init)
    have h_s'_fresh : s' ∉ initialState n :: (play ++ [s]) := by
      exact
        putnam_2025_a3_6_2 n hn play s s' (strat_ne_initial s h_s_ne_init) h_s'_notin_play h_s_ne_s'
    have h_valid_next : IsValidGamePlay (play ++ [s, s']) := by
      exact
        putnam_2025_a3_6_3 n hn play s s' h_chain h_nodup (strat_valid s h_s_ne_init) h_s'_fresh
    have h_bal_next : Balanced (play ++ [s, s']) := by
      apply putnam_2025_a3_6_4 n hn strategy Balanced h_Balanced_def play s h_bal h_s_ne_init s' rfl h_s'_ne_init h_inv
    apply putnam_2025_a3_6_5 n hn strategy Balanced h_Balanced_def play s IH s' rfl h_valid_next h_bal_next

lemma putnam_2025_a3_5
  (n : ℕ)
  (hn : (1 : ℕ) ≤ n)
  (flip : Fin (3 : ℕ) → Fin (3 : ℕ))
  (h_flip : flip = fun (x : Fin (3 : ℕ)) =>
    if x = (1 : Fin (3 : ℕ)) then (2 : Fin (3 : ℕ))
    else if x = (2 : Fin (3 : ℕ)) then (1 : Fin (3 : ℕ)) else (0 : Fin (3 : ℕ)))
  (flip_inv : ∀ (x : Fin (3 : ℕ)), flip (flip x) = x)
  (flip_ne_self : ∀ (x : Fin (3 : ℕ)), x ≠ (0 : Fin (3 : ℕ)) → flip x ≠ x)
  (flip_ne_zero : ∀ (x : Fin (3 : ℕ)), x ≠ (0 : Fin (3 : ℕ)) → flip x ≠ (0 : Fin (3 : ℕ)))
  (flip_valid : ∀ (x : Fin (3 : ℕ)), x ≠ (0 : Fin (3 : ℕ)) → x.val + (1 : ℕ) = (flip x).val ∨ (flip x).val + (1 : ℕ) = x.val)
  (strategy : GameString n → GameString n)
  (h_strategy : strategy = fun (s : GameString n) =>
    let nz := Finset.univ.filter (fun i => s i ≠ (0 : Fin (3 : ℕ)));
    if h : nz.Nonempty then
      let k := nz.max' h;
      update s k (flip (s k))
    else s)
  (strat_basic :
    ∀ (s : GameString n),
      s ≠ initialState n →
        ∃ (k : Fin n),
          s k ≠ (0 : Fin (3 : ℕ)) ∧
            strategy s = update s k (flip (s k)) ∧ ∀ (j : Fin n), s j ≠ (0 : Fin (3 : ℕ)) → j ≤ k)
  (strat_inv : ∀ (s : GameString n), s ≠ initialState n → strategy (strategy s) = s)
  (strat_valid : (s : GameString n) → s ≠ initialState n → isValidMove s (strategy s))
  (s : GameString n)
  (hs : s ≠ initialState n) :
  @strategy s ≠ initialState n :=
by
  rcases strat_basic s hs with ⟨k, hk_nz, h_eq, -⟩
  intro h_contra
  have h_k := congr_fun h_contra k
  rw [h_eq] at h_k
  rw [Function.update_apply] at h_k
  rw [if_pos rfl] at h_k
  exact flip_ne_zero (s k) hk_nz h_k

lemma putnam_2025_a3_4_0 (n : ℕ)
  (flip : Fin 3 → Fin 3)
  (flip_valid : ∀ (x : Fin 3), x ≠ (0 : Fin 3) → x.val + (1 : ℕ) = (flip x).val ∨ (flip x).val + (1 : ℕ) = x.val)
  (s : GameString n)
  (i : Fin n)
  (hk_nz : s i ≠ (0 : Fin 3)) :
  (s i).val + (1 : ℕ) = (flip (s i)).val ∨ (flip (s i)).val + (1 : ℕ) = (s i).val := by
  let x := s i
  have h_x_nz : x ≠ 0 := hk_nz
  have h_inst := flip_valid x
  have h_res := h_inst h_x_nz
  exact h_res

lemma putnam_2025_a3_4 (n : ℕ) (hn : (1 : ℕ) ≤ n)
  (flip : Fin (3 : ℕ) → Fin (3 : ℕ))
  (h_flip_def : flip = fun (x : Fin (3 : ℕ)) =>
    if x = (1 : Fin (3 : ℕ)) then (2 : Fin (3 : ℕ))
    else if x = (2 : Fin (3 : ℕ)) then (1 : Fin (3 : ℕ)) else (0 : Fin (3 : ℕ)))
  (flip_inv : ∀ (x : Fin (3 : ℕ)), flip (flip x) = x)
  (flip_ne_self : ∀ (x : Fin (3 : ℕ)), x ≠ (0 : Fin (3 : ℕ)) → flip x ≠ x)
  (flip_ne_zero : ∀ (x : Fin (3 : ℕ)), x ≠ (0 : Fin (3 : ℕ)) → flip x ≠ (0 : Fin (3 : ℕ)))
  (flip_valid : ∀ (x : Fin (3 : ℕ)), x ≠ (0 : Fin (3 : ℕ)) → x.val + (1 : ℕ) = (flip x).val ∨ (flip x).val + (1 : ℕ) = x.val)
  (strategy : GameString n → GameString n)
  (h_strategy_def : strategy = fun (s : GameString n) =>
    let nz := Finset.univ.filter (fun i => s i ≠ (0 : Fin 3));
    if h : nz.Nonempty then
      let k := nz.max' h;
      update s k (flip (s k))
    else s)
  (strat_basic : ∀ (s : GameString n),
    s ≠ initialState n →
      ∃ (k : Fin n),
        s k ≠ (0 : Fin (3 : ℕ)) ∧
          strategy s = update s k (flip (s k)) ∧ ∀ (j : Fin n), s j ≠ (0 : Fin (3 : ℕ)) → j ≤ k)
  (strat_inv : ∀ (s : GameString n), s ≠ initialState n → strategy (strategy s) = s)
  (s : GameString n)
  (hs : s ≠ initialState n) :
  isValidMove s (strategy s) :=
by
  rcases strat_basic s hs with ⟨k, hk_nz, hk_strat_eq, _⟩
  rw [hk_strat_eq]
  constructor
  .
    refine ⟨k, ?_, ?_⟩
    .
      simp only [Function.update]
      split_ifs
      .
        exact (flip_ne_self (s k) hk_nz).symm
      .
        contradiction
    .
      intro i hi
      simp only [Function.update, ne_eq] at hi
      split_ifs at hi with h
      .
        exact h
      .
        contradiction
  .
    intro i hi
    simp only [Function.update, ne_eq] at hi ⊢
    split_ifs at hi with h_ik
    .
      subst h_ik
      split_ifs
      .
        exact flip_valid (s i) hk_nz
      .
        contradiction
    .
      contradiction

lemma putnam_2025_a3_2 (n : ℕ) (s : GameString n)
  (nz : Finset (Fin n)) (h_nz : nz = {i : Fin n | s i ≠ (0 : Fin 3)})
  (h : nz.Nonempty) (k : Fin n) (h_k : k = nz.max' h) :
  ∀ (j : Fin n), s j ≠ (0 : Fin 3) → j ≤ k := by
  intro j hj
  rw [h_k]
  apply Finset.le_max'
  rw [← Finset.mem_coe, h_nz]
  simp only [Set.mem_setOf_eq]
  exact hj

theorem putnam_2025_a3 (n : ℕ) (hn : 1 ≤ n) : ¬AliceHasWinningStrategy n := by
  let flip (x : Fin 3) : Fin 3 :=
    if x = 1 then 2 else if x = 2 then 1 else 0
  have flip_inv (x : Fin 3) : flip (flip x) = x := by
    dsimp [flip]; fin_cases x <;> simp
  have flip_ne_self (x : Fin 3) : x ≠ 0 → flip x ≠ x := by
    dsimp [flip]; fin_cases x <;> simp
  have flip_ne_zero (x : Fin 3) : x ≠ 0 → flip x ≠ 0 := by
    dsimp [flip]; fin_cases x <;> simp
  have flip_valid (x : Fin 3) : x ≠ 0 → (x.val + 1 = (flip x).val ∨ (flip x).val + 1 = x.val) := by
    dsimp [flip]; fin_cases x <;> simp
  let strategy (s : GameString n) : GameString n :=
    let nz := Finset.univ.filter (fun i => s i ≠ 0)
    if h : nz.Nonempty then
      let k := nz.max' h
      Function.update s k (flip (s k))
    else s
  have strat_basic (s : GameString n) (hs : s ≠ initialState n) :
      ∃ k, s k ≠ 0 ∧
           strategy s = Function.update s k (flip (s k)) ∧
           (∀ j, s j ≠ 0 → j ≤ k) := by
    let nz := Finset.univ.filter (fun i => s i ≠ 0)
    have h : nz.Nonempty := by exact putnam_2025_a3_0 n hn s hs nz rfl
    let k := nz.max' h
    have hk : s k ≠ 0 := by
      exact putnam_2025_a3_1 n s {i : Fin n | s i ≠ (0 : Fin (3 : ℕ))} rfl h k rfl
    have hmax : ∀ j, s j ≠ 0 → j ≤ k := by
      apply putnam_2025_a3_2 n s nz (by simp [nz]) h k rfl

    use k, hk
    simp [strategy]; rw [dif_pos h]; exact ⟨rfl, hmax⟩
  have strat_inv (s : GameString n) (hs : s ≠ initialState n) :
      strategy (strategy s) = s := by
      apply putnam_2025_a3_3 n hn flip rfl flip_inv flip_ne_self flip_ne_zero flip_valid strategy rfl strat_basic s hs
  have strat_valid (s : GameString n) (hs : s ≠ initialState n) :
      isValidMove s (strategy s) := by
      apply putnam_2025_a3_4 n hn flip rfl flip_inv flip_ne_self flip_ne_zero flip_valid strategy rfl strat_basic strat_inv s hs
  have strat_ne_initial (s : GameString n) (hs : s ≠ initialState n) :
      strategy s ≠ initialState n := by
      apply putnam_2025_a3_5 n hn flip rfl flip_inv flip_ne_self flip_ne_zero flip_valid strategy rfl strat_basic strat_inv strat_valid s hs
  let Balanced (play : List (GameString n)) :=
    ∀ s ∈ play, s ≠ initialState n → strategy s ∈ play
  intro h_win
  have step : ∀ play, HasWinningStrategy n play → Balanced play → False := by
    apply putnam_2025_a3_6 n hn flip rfl flip_inv flip_ne_self flip_ne_zero flip_valid strategy rfl strat_basic strat_inv strat_valid strat_ne_initial Balanced rfl
  exact step [] h_win (by simp [Balanced])


#print axioms putnam_2025_a3
