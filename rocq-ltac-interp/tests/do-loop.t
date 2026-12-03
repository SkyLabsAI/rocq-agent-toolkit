  $ export WORKSPACE="$TESTDIR/../../../.."
  $ export PATH="$WORKSPACE/_build/install/default/bin:$PATH"
  $ export ROCQPATH="$WORKSPACE/_build/install/default/lib/coq/user-contrib"
  $ export ROCQLIB="$WORKSPACE/_build/install/default/lib/coq"
  $ export OCAMLPATH="$WORKSPACE/_build/install/default/lib"
  $ export DUNE_CACHE=disabled

  $ mkdir deterministic_name && cd deterministic_name
  $ cat > dune-project <<EOF
  > (lang dune 3.26)
  > (using rocq 0.15)
  > (name test)
  > EOF
  $ cat > dune <<EOF
  > (include_subdirs qualified)
  > (rocq.theory
  >  (name roq_agent_toolkit.cram.multi_task)
  >  (theories
  >   rocq-stdlib rocq-core.ltac2
  >   rocq-equations.core rocq-equations.prop rocq-equations.type))
  > EOF
  $ cat > test.v <<EOF
  > Lemma test : True.
  > Proof.
  >   do 20 apply (fun x => x).
  >   exact I.
  > Qed.
  > EOF

  $ uv run tacinterp -1 test.v Lemma:test
  0/ do 20 apply (fun x => x).
    > run_command("1: apply (fun x => x).")
    > run_command("1: apply (fun x => x).")
    > run_command("1: apply (fun x => x).")
    > run_command("1: apply (fun x => x).")
    > run_command("1: apply (fun x => x).")
    > run_command("1: apply (fun x => x).")
    > run_command("1: apply (fun x => x).")
    > run_command("1: apply (fun x => x).")
    > run_command("1: apply (fun x => x).")
    > run_command("1: apply (fun x => x).")
    > run_command("1: apply (fun x => x).")
    > run_command("1: apply (fun x => x).")
    > run_command("1: apply (fun x => x).")
    > run_command("1: apply (fun x => x).")
    > run_command("1: apply (fun x => x).")
    > run_command("1: apply (fun x => x).")
    > run_command("1: apply (fun x => x).")
    > run_command("1: apply (fun x => x).")
    > run_command("1: apply (fun x => x).")
    > run_command("1: apply (fun x => x).")
  1/ exact I.
    > run_command("1: exact I.")
