#!/bin/bash
# usage: lane.sh JOBFILE ; each line: TAG|ENV|CMD   (results appended to res_TAG.txt)
cd /home/user/mordor/experiments/amalgamation/verdict438
while IFS='|' read -r tag envs cmd; do
  [ -z "$tag" ] && continue
  ( export $envs; eval "$cmd" ) > r_$tag.txt 2>&1
  echo "$tag :: $(grep -h 'RESULT' r_$tag.txt | cut -c1-160)" >> lanes_done.txt
done < $1
echo "LANE $1 DONE" >> lanes_done.txt
