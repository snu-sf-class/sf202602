From Stdlib Require Import String List Bool.
From ITreeS Require Import ITreeDefinition.

Import ListNotations ITree ITreeNotations.
Local Open Scope string_scope.
Local Open Scope itree_scope.

(** Exercise: repeatedly read a string. Stop on exactly "quit"; otherwise
    print that string immediately and continue. Use [ITree.iter] so that
    the program also supports an infinite sequence of inputs. *)
Variant echoE : Type -> Type :=
| Input : echoE string
| Print (message : string) : echoE unit.

Definition echo : itree echoE unit :=
  ITree.iter
    (fun _ : unit =>
      message <- trigger Input;;
      if String.eqb message "quit" then Ret (inr tt)
      else trigger (Print message);; Ret (inl tt))
    tt.

(** Everything below is supplied test infrastructure, not an exercise.
    [run] observes a finite execution: [inputs] supplies replies to [Input],
    and the trace records both inputs and prints in their actual order.
    Running out of input means waiting, not program termination.
    Fuel bounds observation of a potentially infinite tree, including Tau. *)
Inductive observation : Type :=
| Received (message : string)
| Printed (message : string).

Inductive outcome : Type :=
| Terminated
| WaitingForInput
| OutOfFuel.

Record execution : Type := Result {
  trace : list observation;
  remaining_inputs : list string;
  stopped : outcome;
}.

Definition record_event (event : observation) (result : execution) : execution :=
  Result (event :: trace result) (remaining_inputs result) (stopped result).

Fixpoint run (fuel : nat) (inputs : list string) (program : itree echoE unit)
    : execution :=
  match fuel with
  | O => Result [] inputs OutOfFuel
  | S fuel' =>
      match observe program with
      | RetF _ => Result [] inputs Terminated
      | TauF next => run fuel' inputs next
      | VisF event k =>
          match event in echoE X return (X -> itree echoE unit) -> execution with
          | Input => fun k =>
              match inputs with
              | [] => Result [] [] WaitingForInput
              | message :: rest =>
                  record_event (Received message) (run fuel' rest (k message))
              end
          | Print message => fun k =>
              record_event (Printed message) (run fuel' inputs (k tt))
          end k
      end
  end.

Definition observation_eq_dec (x y : observation) : {x = y} + {x <> y}.
Proof. decide equality; apply string_dec. Defined.

Definition outcome_eq_dec (x y : outcome) : {x = y} + {x <> y}.
Proof. decide equality. Defined.

Definition execution_eq_dec (x y : execution) : {x = y} + {x <> y}.
Proof.
  decide equality.
  - apply outcome_eq_dec.
  - apply list_eq_dec. apply string_dec.
  - apply list_eq_dec. apply observation_eq_dec.
Defined.

Definition check (inputs : list string) (expected : execution) : bool :=
  if execution_eq_dec (run 100 inputs echo) expected then true else false.

(** Each test should evaluate to [true]. The "quit" input is never printed,
    and input after "quit" must remain unused. Without "quit", finite input
    should leave the program waiting for another string. *)
Definition echo_tests : list (string * bool) :=
  [("quit immediately",
      check ["quit"]
        (Result [Received "quit"] [] Terminated));
   ("echo one string",
      check ["hello"; "quit"]
        (Result [Received "hello"; Printed "hello"; Received "quit"] [] Terminated));
   ("echo several strings and stop reading at quit",
      check ["one"; "two"; "quit"; "unused"]
        (Result [Received "one"; Printed "one"; Received "two"; Printed "two";
                 Received "quit"] ["unused"] Terminated));
   ("echo the empty string",
      check [""; "quit"]
        (Result [Received ""; Printed ""; Received "quit"] [] Terminated));
   ("quit is case sensitive",
      check ["Quit"; "quit"]
        (Result [Received "Quit"; Printed "Quit"; Received "quit"] [] Terminated));
   ("continue waiting when quit has not arrived",
      check ["hello"; "world"]
        (Result [Received "hello"; Printed "hello";
                 Received "world"; Printed "world"] [] WaitingForInput));
   ("wait for the first input",
      check [] (Result [] [] WaitingForInput))].

(* Run [Compute echo_tests.] to see the named test results. *)
Example echo_tests_pass : List.map snd echo_tests = List.repeat true 7.
Proof. vm_compute. reflexivity. Qed.
